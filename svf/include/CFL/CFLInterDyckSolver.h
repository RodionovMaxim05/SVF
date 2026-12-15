#ifndef INCLUDE_CFL_InterleavedDyckSolver_H_
#define INCLUDE_CFL_InterleavedDyckSolver_H_

#include "CFL/CFGrammar.h"
#include "CFL/CFLSolver.h"
#include "Graphs/CFLGraph.h"
#include "Graphs/ICFGNode.h"
#include "Graphs/PAG.h"
#include "LAGraph.h"
#include "Util/Options.h"
#include "Util/SVFUtil.h"
#include "cfl_idr.h"

#include <algorithm>
#include <array>
#include <cassert>
#include <memory>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace SVF
{

/// Available alias methods :
/// - `IDR_ALIAS`
/// - `IDR_ALIAS_PARITY`
/// - `IDR_ALIAS_PARITY2`
/// - `IDR_ALIAS_SE`
/// - `IDR_ALIAS_EXCLUDE`
/// - `IDR_ALIAS_PROJECT`
/// - `IDR_ALIAS_ALL`
inline decltype(IDR_ALIAS) idrMethod = IDR_ALIAS_PARITY;

class CFLInterDyckSolver : public CFLSolver
{
public:
    CFLInterDyckSolver(CFLGraph* _graph, CFGrammar* _grammar,
                       const PAG* _pag = nullptr)
        : CFLSolver(_graph, _grammar), pag_(_pag),
          NormalMatrix{nullptr, nullptr}, Output{nullptr, nullptr}
    {
        char msg[LAGRAPH_MSG_LEN];
        int initInfo = LAGraph_Init(msg);
        if (initInfo != static_cast<int>(GrB_SUCCESS) &&
            initInfo != static_cast<int>(GrB_INVALID_VALUE))
        {
            SVFUtil::errs() << "LAGraph_Init failed with status " << initInfo
                            << ": " << msg << '\n';
            std::abort();
        }

        const auto& terminals = grammar->getTerminals();
        callKind_ = terminals.count("call") ? grammar->strToKind("call") : -1;
        callBarKind_ =
            terminals.count("callbar") ? grammar->strToKind("callbar") : -1;
        retKind_ = terminals.count("ret") ? grammar->strToKind("ret") : -1;
        retBarKind_ =
            terminals.count("retbar") ? grammar->strToKind("retbar") : -1;
        gepKind_ = terminals.count("gep") ? grammar->strToKind("gep") : -1;
        gepBarKind_ =
            terminals.count("gepbar") ? grammar->strToKind("gepbar") : -1;
        epsilonKind_ =
            terminals.count("epsilon") ? grammar->strToKind("epsilon") : -1;

        for (int k : {callKind_, retKind_, gepKind_, gepBarKind_})
        {
            if (k != -1)
                bracketKinds.insert(k);
        }

        static const std::unordered_set<std::string> normalTermNames = {
            "load", "loadbar", "store",      "storebar",
            "addr", "addrbar", "copy",       "copybar",
            "vgep", "vgepbar", "variantgep", "variantgepbar",
        };

        for (auto&& [termStr, termId] : terminals)
        {
            if (normalTermNames.count(termStr))
            {
                copyKinds_.insert(termId);
            }
        }

        if (useCustomGrammar())
        {
            analyzeGrammarAttributes();
            setupPlainTermLayout();
        }

        // Initialize nextCallContextId_ past all existing direct call/ret
        // attributes
        for (const auto& edgeIt : graph->getCFLEdges())
        {
            auto edgeKind = edgeIt->getEdgeKindWithMask();
            if ((callKind_ != -1 && edgeKind == callKind_) ||
                (retKind_ != -1 && edgeKind == retKind_) ||
                (callBarKind_ != -1 && edgeKind == callBarKind_) ||
                (retBarKind_ != -1 && edgeKind == retBarKind_))
            {
                nextCallContextId_ = std::max<size_t>(
                    nextCallContextId_,
                    static_cast<size_t>(edgeIt->getEdgeAttri()) + 1);
            }
        }
    }

    CFLInterDyckSolver(const CFLInterDyckSolver&) = delete;
    CFLInterDyckSolver& operator=(const CFLInterDyckSolver&) = delete;
    CFLInterDyckSolver(CFLInterDyckSolver&&) = delete;
    CFLInterDyckSolver& operator=(CFLInterDyckSolver&&) = delete;

    enum class TermKind : uint8_t
    {
        Normal,
        OpenBracket,
        CloseBracket,
        OpenParenthesis,
        CloseParenthesis,
    };

    bool pushIntoWorklist(const CFLEdge* item) override
    {
        if (item == nullptr)
            return false;

        // Will redo the initialization in initialize() anyway.
        // Just set the flag, that we are not done
        yetToBeSolved = true;
        return true;
    }

    bool isWorklistEmpty() override
    {
        return !yetToBeSolved;
    }

    /// Compute the maximum bracket and parenthesis indices from graph edges
    /// or custom grammar declarations
    void setMaxInds()
    {
        braAttrToIdx_.clear();
        parAttrToIdx_.clear();
        callMaxFunInd = 0;
        gepMaxInd = 0;

        if (useCustomGrammar())
        {
            if (isBraIndexedInGrammar())
            {
                const auto& declaredBra = getDeclaredBraAttrs();
                std::unordered_set<unsigned> declaredSet(declaredBra.begin(),
                                                         declaredBra.end());
                std::vector<unsigned> activeBraAttrs;
                for (const auto& edgeIt : graph->getCFLEdges())
                {
                    auto edgeKind = edgeIt->getEdgeKindWithMask();
                    if ((gepKind_ != -1 && edgeKind == gepKind_) ||
                        (gepBarKind_ != -1 && edgeKind == gepBarKind_))
                    {
                        auto attr =
                            static_cast<unsigned>(edgeIt->getEdgeAttri());
                        if (declaredSet.count(attr))
                            activeBraAttrs.push_back(attr);
                    }
                }
                std::sort(activeBraAttrs.begin(), activeBraAttrs.end());
                activeBraAttrs.erase(
                    std::unique(activeBraAttrs.begin(), activeBraAttrs.end()),
                    activeBraAttrs.end());

                for (size_t i = 0; i < activeBraAttrs.size(); ++i)
                    braAttrToIdx_[activeBraAttrs[i]] = i;
                gepMaxInd = braAttrToIdx_.size();
            }
            else
            {
                gepMaxInd = hasAnyBraTerminal() ? 1 : 0;
            }
        }

        std::vector<unsigned> activeParAttrs;
        for (const auto& edgeIt : graph->getCFLEdges())
        {
            auto edgeKind = edgeIt->getEdgeKindWithMask();
            auto attr = static_cast<unsigned>(edgeIt->getEdgeAttri());
            if ((callKind_ != -1 && edgeKind == callKind_) ||
                (retKind_ != -1 && edgeKind == retKind_) ||
                (callBarKind_ != -1 && edgeKind == callBarKind_) ||
                (retBarKind_ != -1 && edgeKind == retBarKind_))
            {
                activeParAttrs.push_back(attr);
            }
            else if (!useCustomGrammar() &&
                     ((gepKind_ != -1 && edgeKind == gepKind_) ||
                      (gepBarKind_ != -1 && edgeKind == gepBarKind_)))
            {
                gepMaxInd =
                    std::max<size_t>(static_cast<size_t>(attr) + 1, gepMaxInd);
            }
        }

        std::sort(activeParAttrs.begin(), activeParAttrs.end());
        activeParAttrs.erase(
            std::unique(activeParAttrs.begin(), activeParAttrs.end()),
            activeParAttrs.end());

        for (size_t i = 0; i < activeParAttrs.size(); ++i)
            parAttrToIdx_[activeParAttrs[i]] = i;
        callMaxFunInd = parAttrToIdx_.size();

        rawGepMaxInd_ = gepMaxInd;
        if (shouldDoubleGepBrackets())
            gepMaxInd *= 2;
    }

    /// Return an existing call context attribute for an indirect callsite, or
    /// allocate a new one
    CFGrammar::Attribute getOrCreateIndCallContext(const CallICFGNode* cs)
    {
        auto it = indCallContextMap_.find(cs);
        if (it != indCallContextMap_.end())
            return it->second;

        assert(
            nextCallContextId_ <= 0xFFFF &&
            "Call context attribute exceeds 16-bit CFGrammar::Attribute limit");
        CFGrammar::Attribute attr =
            static_cast<CFGrammar::Attribute>(nextCallContextId_++);
        indCallContextMap_.emplace(cs, attr);
        return attr;
    }

    /// Add a context-sensitive call edge from an actual argument to a formal
    /// parameter
    void addIndCallEdge(NodeID src, NodeID dst, const CallICFGNode* cs)
    {
        if (callKind_ == -1 || !graph->hasGNode(src) || !graph->hasGNode(dst))
            return;

        CFGrammar::Attribute attr = getOrCreateIndCallContext(cs);
        CFLNode* srcNode = graph->getGNode(src);
        CFLNode* dstNode = graph->getGNode(dst);

        auto addEdge = [&](CFLNode* from, CFLNode* to, int kind) {
            if (kind == -1)
                return;
            CFGrammar::Kind attrKind = CFGrammar::getAttributedKind(attr, kind);
            if (graph->hasEdge(from, to, attrKind) == nullptr)
                if (const CFLEdge* edge = graph->addCFLEdge(from, to, attrKind))
                    pushIntoWorklist(edge);
        };

        addEdge(srcNode, dstNode, callKind_);
        addEdge(dstNode, srcNode, callBarKind_);
    }

    /// Add a context-sensitive return edge from a callee return node to a
    /// callsite return node
    void addIndRetEdge(NodeID src, NodeID dst, const CallICFGNode* cs)
    {
        if (retKind_ == -1 || !graph->hasGNode(src) || !graph->hasGNode(dst))
            return;

        CFGrammar::Attribute attr = getOrCreateIndCallContext(cs);
        CFLNode* srcNode = graph->getGNode(src);
        CFLNode* dstNode = graph->getGNode(dst);

        auto addEdge = [&](CFLNode* from, CFLNode* to, int kind) {
            if (kind == -1)
                return;
            CFGrammar::Kind attrKind = CFGrammar::getAttributedKind(attr, kind);
            if (graph->hasEdge(from, to, attrKind) == nullptr)
                if (const CFLEdge* edge = graph->addCFLEdge(from, to, attrKind))
                    pushIntoWorklist(edge);
        };

        addEdge(srcNode, dstNode, retKind_);
        addEdge(dstNode, srcNode, retBarKind_);
    }

    void convertResults(GrB_Matrix matrix)
    {
        GrB_Index nonZeroElems = 0;

        checkResult(GrB_Matrix_nvals(&nonZeroElems, matrix),
                    "GrB_Matrix_nvals");
        std::vector<GrB_Index> rowIndices(nonZeroElems);
        std::vector<GrB_Index> colIndices(nonZeroElems);
        auto vals = std::make_unique<bool[]>(nonZeroElems);
        checkResult(GrB_Matrix_extractTuples_BOOL(rowIndices.data(),
                                                  colIndices.data(), vals.get(),
                                                  &nonZeroElems, matrix),
                    "GrB_Matrix_extractTuples_BOOL");

        CFGrammar::Kind startKind = graph->getStartKind();
        for (size_t i = 0; i < nonZeroElems; ++i)
        {
            if (!vals[i])
                continue;

            auto src = LAGraphToSVFNodes[rowIndices[i]];
            auto dst = LAGraphToSVFNodes[colIndices[i]];
            graph->addCFLEdge(graph->getGNode(src), graph->getGNode(dst),
                              startKind);
            graph->addCFLEdge(graph->getGNode(dst), graph->getGNode(src),
                              startKind);
        }
    }

    void reset()
    {
        TermToMatrix.clear();
        plainMatrices.clear();
        plainMatricesHolder.clear();
        Output.reset();
        NormalMatrix.reset();
    }

    void setupGraphNodesMaps()
    {
        SVFToLAGraphNodes.clear();
        LAGraphToSVFNodes.clear();

        NodeID maxNodeId = 0;
        size_t nodeCount = 0;
        for (const auto& [nodeID, node] : *graph)
        {
            maxNodeId = std::max(maxNodeId, nodeID);
            ++nodeCount;
        }
        if (nodeCount == 0)
            return;

        LAGraphToSVFNodes.reserve(nodeCount);
        SVFToLAGraphNodes.assign(static_cast<size_t>(maxNodeId) + 1, -1);

        int idx = 0;
        for (const auto& [nodeID, node] : *graph)
        {
            SVFToLAGraphNodes[nodeID] = idx++;
            LAGraphToSVFNodes.push_back(nodeID);
        }
    }

    void setup()
    {
        reset();
        setMaxInds();
        auto nodeNum = LAGraphToSVFNodes.size();
        const bool custom = useCustomGrammar();

        NormalMatrix = GrBMatrixOwner{&NormalMatrixHolder, GrB_Matrix_free};
        checkResult(
            GrB_Matrix_new(NormalMatrix.get(), GrB_BOOL, nodeNum, nodeNum),
            "GrB_Matrix_new");

        if (custom)
        {
            plainMatricesHolder.assign(IDR_ALIAS_TERMS_COUNT, nullptr);
            for (size_t i = 0; i < plainMatricesHolder.size(); ++i)
            {
                plainMatrices.emplace_back(&plainMatricesHolder[i],
                                           GrB_Matrix_free);
                checkResult(GrB_Matrix_new(plainMatrices[i].get(), GrB_BOOL,
                                           nodeNum, nodeNum),
                            "GrB_Matrix_new");
            }
        }

        parenToVec = {
            {TermKind::OpenParenthesis, std::vector<GrB_Matrix>(callMaxFunInd)},
            {TermKind::CloseParenthesis,
             std::vector<GrB_Matrix>(callMaxFunInd)},
            {TermKind::OpenBracket, std::vector<GrB_Matrix>(gepMaxInd)},
            {TermKind::CloseBracket, std::vector<GrB_Matrix>(gepMaxInd)},
        };

        for (unsigned i = 0; i < callMaxFunInd; ++i)
        {
            for (auto parenthesisKind :
                 {TermKind::OpenParenthesis, TermKind::CloseParenthesis})
            {
                TermToMatrix[parenthesisKind].push_back(GrBMatrixOwner{
                    &parenToVec[parenthesisKind][i], GrB_Matrix_free});
                GrB_Matrix* curTermMatrix =
                    TermToMatrix[parenthesisKind][i].get();
                checkResult(
                    GrB_Matrix_new(curTermMatrix, GrB_BOOL, nodeNum, nodeNum),
                    "GrB_Matrix_new");
            }
        }

        for (unsigned i = 0; i < gepMaxInd; ++i)
        {
            for (auto bracketKind :
                 {TermKind::OpenBracket, TermKind::CloseBracket})
            {
                TermToMatrix[bracketKind].push_back(GrBMatrixOwner{
                    &parenToVec[bracketKind][i], GrB_Matrix_free});
                GrB_Matrix* curTermMatrix = TermToMatrix[bracketKind][i].get();
                checkResult(
                    GrB_Matrix_new(curTermMatrix, GrB_BOOL, nodeNum, nodeNum),
                    "GrB_Matrix_new");
            }
        }

        std::unordered_map<int, std::unordered_set<int>> callOrRetEdges;
        for (auto& edgeIt : graph->getCFLEdges())
        {
            auto edgeKind = edgeIt->getEdgeKindWithMask();
            int srcId = SVFToLAGraphNodes[edgeIt->getSrcID()];
            int dstId = SVFToLAGraphNodes[edgeIt->getDstID()];
            assert(srcId != -1 && dstId != -1);
            if ((callKind_ != -1 && edgeKind == callKind_) ||
                (retKind_ != -1 && edgeKind == retKind_))
            {
                callOrRetEdges[srcId].insert(dstId);
            }
        }

        auto isParallelCallOrRet = [&](int srcId, int dstId) {
            return (callOrRetEdges.count(srcId) > 0 &&
                    callOrRetEdges[srcId].count(dstId) > 0) ||
                   (callOrRetEdges.count(dstId) > 0 &&
                    callOrRetEdges[dstId].count(srcId) > 0);
        };

        struct MatrixTuples
        {
            std::vector<GrB_Index> rows;
            std::vector<GrB_Index> cols;

            void add(GrB_Index r, GrB_Index c)
            {
                rows.push_back(r);
                cols.push_back(c);
            }
        };

        MatrixTuples normalTuples;
        std::vector<MatrixTuples> plainTuples(custom ? IDR_ALIAS_TERMS_COUNT
                                                     : 0);
        std::vector<MatrixTuples> openParTuples(callMaxFunInd);
        std::vector<MatrixTuples> closeParTuples(callMaxFunInd);
        std::vector<MatrixTuples> openBraTuples(gepMaxInd);
        std::vector<MatrixTuples> closeBraTuples(gepMaxInd);

        for (auto& edgeIt : graph->getCFLEdges())
        {
            auto edgeKind = edgeIt->getEdgeKindWithMask();
            int srcId = SVFToLAGraphNodes[edgeIt->getSrcID()];
            int dstId = SVFToLAGraphNodes[edgeIt->getDstID()];
            assert(srcId != -1 && dstId != -1);
            auto attribute = static_cast<unsigned>(edgeIt->getEdgeAttri());

            // In custom mode,
            // addr/addrbar/copy/copybar/store/storebar/load/loadbar/vgep/vgepbar
            // go into separate directed plain matrices; all other
            // normal edges go into NormalMatrix.
            if (custom)
            {
                auto plainIt = plainKindToIdx_.find(edgeKind);
                if (plainIt != plainKindToIdx_.end())
                {
                    if (isParallelCallOrRet(srcId, dstId))
                        continue;

                    plainTuples[plainIt->second].add(srcId, dstId);
                    continue;
                }
            }

            bool isOpenPar =
                (callKind_ != -1 && edgeKind == callKind_) ||
                (custom && retBarKind_ != -1 && edgeKind == retBarKind_);
            bool isClosePar =
                (retKind_ != -1 && edgeKind == retKind_) ||
                (custom && callBarKind_ != -1 && edgeKind == callBarKind_);
            bool isGepEdge = (gepKind_ != -1 && edgeKind == gepKind_) ||
                             (gepBarKind_ != -1 && edgeKind == gepBarKind_);

            if (!custom && copyKinds_.count(edgeKind) == 0 &&
                bracketKinds.count(edgeKind) == 0)
            {
                continue;
            }
            if (custom && copyKinds_.count(edgeKind) == 0 && !isOpenPar &&
                !isClosePar && !isGepEdge)
            {
                continue;
            }

            bool gepIsUnindexed =
                isGepEdge &&
                ((custom && isBraIndexedInGrammar())
                     ? (!braAttrToIdx_.count(attribute))
                     : (!custom && (attribute == 0 ||
                                    unsigned(attribute) >= rawGepMaxInd_)));

            if ((!isOpenPar && !isClosePar && !isGepEdge) || gepIsUnindexed)
            {
                if (isParallelCallOrRet(srcId, dstId))
                    continue;

                normalTuples.add(srcId, dstId);
                normalTuples.add(dstId, srcId);
                continue;
            }

            if (isOpenPar)
            {
                size_t parIdx = parAttrToIdx_.at(attribute);
                openParTuples[parIdx].add(srcId, dstId);
                closeParTuples[parIdx].add(dstId, srcId);

                if (custom)
                {
                    if (callKind_ != -1 && edgeKind == callKind_)
                    {
                        plainTuples[IDR_ALIAS_CALL].add(srcId, dstId);
                        plainTuples[IDR_ALIAS_CALL_BAR].add(dstId, srcId);
                    }
                    else if (retBarKind_ != -1 && edgeKind == retBarKind_)
                    {
                        plainTuples[IDR_ALIAS_RET_BAR].add(srcId, dstId);
                        plainTuples[IDR_ALIAS_RET].add(dstId, srcId);
                    }
                }
            }
            else if (isClosePar)
            {
                size_t parIdx = parAttrToIdx_.at(attribute);
                closeParTuples[parIdx].add(srcId, dstId);
                openParTuples[parIdx].add(dstId, srcId);

                if (custom)
                {
                    if (retKind_ != -1 && edgeKind == retKind_)
                    {
                        plainTuples[IDR_ALIAS_RET].add(srcId, dstId);
                        plainTuples[IDR_ALIAS_RET_BAR].add(dstId, srcId);
                    }
                    else if (callBarKind_ != -1 && edgeKind == callBarKind_)
                    {
                        plainTuples[IDR_ALIAS_CALL_BAR].add(srcId, dstId);
                        plainTuples[IDR_ALIAS_CALL].add(dstId, srcId);
                    }
                }
            }
            else if (isGepEdge)
            {
                if (gepBarKind_ != -1 && edgeKind == gepBarKind_)
                    std::swap(srcId, dstId);

                size_t braIdx = attribute;
                if (custom)
                {
                    braIdx = isBraIndexedInGrammar()
                                 ? braAttrToIdx_.at(attribute)
                                 : 0;
                }

                if (shouldDoubleGepBrackets())
                {
                    openBraTuples[braIdx].add(srcId, dstId);
                    closeBraTuples[braIdx].add(dstId, srcId);

                    openBraTuples[rawGepMaxInd_ + braIdx].add(dstId, srcId);
                    closeBraTuples[rawGepMaxInd_ + braIdx].add(srcId, dstId);
                }
                else
                {
                    openBraTuples[braIdx].add(srcId, dstId);
                    closeBraTuples[braIdx].add(dstId, srcId);
                }
            }
            else
            {
                assert(false && "unreachable");
            }
        }

        size_t maxTupleCount = normalTuples.rows.size();
        for (const auto& t : plainTuples)
            maxTupleCount = std::max(maxTupleCount, t.rows.size());
        for (const auto& t : openParTuples)
            maxTupleCount = std::max(maxTupleCount, t.rows.size());
        for (const auto& t : closeParTuples)
            maxTupleCount = std::max(maxTupleCount, t.rows.size());
        for (const auto& t : openBraTuples)
            maxTupleCount = std::max(maxTupleCount, t.rows.size());
        for (const auto& t : closeBraTuples)
            maxTupleCount = std::max(maxTupleCount, t.rows.size());

        std::unique_ptr<bool[]> trueVals;
        if (maxTupleCount > 0)
        {
            trueVals = std::make_unique<bool[]>(maxTupleCount);
            std::fill_n(trueVals.get(), maxTupleCount, true);
        }

        auto buildBoolMatrix = [&](GrB_Matrix target,
                                   const MatrixTuples& tuples) {
            if (tuples.rows.empty())
                return;
            checkResult(GrB_Matrix_build_BOOL(
                            target, tuples.rows.data(), tuples.cols.data(),
                            trueVals.get(),
                            static_cast<GrB_Index>(tuples.rows.size()),
                            GrB_LOR),
                        "GrB_Matrix_build_BOOL");
        };

        buildBoolMatrix(*NormalMatrix, normalTuples);
        for (size_t i = 0; i < plainTuples.size(); ++i)
            buildBoolMatrix(*plainMatrices[i], plainTuples[i]);
        for (unsigned i = 0; i < callMaxFunInd; ++i)
        {
            buildBoolMatrix(*TermToMatrix[TermKind::OpenParenthesis][i],
                            openParTuples[i]);
            buildBoolMatrix(*TermToMatrix[TermKind::CloseParenthesis][i],
                            closeParTuples[i]);
        }
        for (unsigned i = 0; i < gepMaxInd; ++i)
        {
            buildBoolMatrix(*TermToMatrix[TermKind::OpenBracket][i],
                            openBraTuples[i]);
            buildBoolMatrix(*TermToMatrix[TermKind::CloseBracket][i],
                            closeBraTuples[i]);
        }

        if (pag_ != nullptr && callMaxFunInd > 0)
        {
            int addrKind = grammar->getTerminals().count("addr")
                               ? grammar->strToKind("addr")
                               : -1;
            std::unordered_set<int> globalLAGraphNodes;

            for (int laNodeId = 0;
                 laNodeId < static_cast<int>(LAGraphToSVFNodes.size());
                 ++laNodeId)
            {
                NodeID svfNodeId = LAGraphToSVFNodes[laNodeId];
                if (!pag_->hasGNode(svfNodeId))
                    continue;

                const PAGNode* pagNode = pag_->getGNode(svfNodeId);

                // Check whether the node is a global/static/constant object,
                // or a field (GepObjVar) of such an object
                const BaseObjVar* baseObj = nullptr;
                if (const auto* bObj = SVFUtil::dyn_cast<BaseObjVar>(pagNode))
                {
                    baseObj = bObj;
                }
                else if (const auto* gObj =
                             SVFUtil::dyn_cast<GepObjVar>(pagNode))
                {
                    baseObj = gObj->getBaseObj();
                }

                bool isGlobalOrConstObj = baseObj &&
                                          !SVFUtil::isa<StackObjVar>(baseObj) &&
                                          !SVFUtil::isa<HeapObjVar>(baseObj);

                if (isGlobalOrConstObj)
                {
                    // Add the ObjVar itself
                    globalLAGraphNodes.insert(laNodeId);

                    // Looking for related ValVar entities that include an Addr
                    // edge originating from this object
                    if (addrKind != -1 && graph->hasGNode(svfNodeId))
                    {
                        CFLNode* cflObjNode = graph->getGNode(svfNodeId);
                        for (const CFLEdge* outEdge : cflObjNode->getOutEdges())
                        {
                            if (outEdge->getEdgeKindWithMask() == addrKind)
                            {
                                NodeID dstSvfId = outEdge->getDstID();
                                if (dstSvfId < SVFToLAGraphNodes.size() &&
                                    SVFToLAGraphNodes[dstSvfId] != -1)
                                {
                                    globalLAGraphNodes.insert(
                                        SVFToLAGraphNodes[dstSvfId]);
                                }
                            }
                        }
                    }
                }
                // In case the address of a global variable is represented
                // via GlobalValVar
                else if (SVFUtil::isa<GlobalValVar>(pagNode))
                {
                    globalLAGraphNodes.insert(laNodeId);
                }
            }

            if (!globalLAGraphNodes.empty())
            {
                std::vector<GrB_Index> diagIndices(globalLAGraphNodes.begin(),
                                                   globalLAGraphNodes.end());
                std::sort(diagIndices.begin(), diagIndices.end());

                const GrB_Index diagCount =
                    static_cast<GrB_Index>(diagIndices.size());
                if (diagCount > maxTupleCount)
                {
                    trueVals = std::make_unique<bool[]>(diagCount);
                    std::fill_n(trueVals.get(), diagCount, true);
                }

                GrB_Matrix globalDiagHolder = nullptr;
                GrBMatrixOwner globalDiag{&globalDiagHolder, GrB_Matrix_free};
                checkResult(GrB_Matrix_new(globalDiag.get(), GrB_BOOL, nodeNum,
                                           nodeNum),
                            "GrB_Matrix_new");
                checkResult(
                    GrB_Matrix_build_BOOL(*globalDiag, diagIndices.data(),
                                          diagIndices.data(), trueVals.get(),
                                          diagCount, GrB_LOR),
                    "GrB_Matrix_build_BOOL");

                auto addGlobalDiag = [&](GrB_Matrix* targetMat) {
                    GrB_Index nvals = 0;
                    checkResult(GrB_Matrix_nvals(&nvals, *targetMat),
                                "GrB_Matrix_nvals");
                    if (nvals == 0)
                    {
                        checkResult(GrB_Matrix_free(targetMat),
                                    "GrB_Matrix_free");
                        checkResult(GrB_Matrix_dup(targetMat, *globalDiag),
                                    "GrB_Matrix_dup");
                    }
                    else
                    {
                        checkResult(GrB_Matrix_eWiseAdd_BinaryOp(
                                        *targetMat, nullptr, nullptr, GrB_LOR,
                                        *targetMat, *globalDiag, nullptr),
                                    "GrB_Matrix_eWiseAdd_BinaryOp");
                    }
                };

                // Hang loops OpenParenthesis[i](u, u) and
                // CloseParenthesis[i](u, u) for all i in [0, callMaxFunInd)
                for (unsigned i = 0; i < callMaxFunInd; ++i)
                {
                    addGlobalDiag(
                        TermToMatrix[TermKind::OpenParenthesis][i].get());
                    addGlobalDiag(
                        TermToMatrix[TermKind::CloseParenthesis][i].get());
                }

                if (custom)
                {
                    for (IdrAliasTerm slot :
                         {IDR_ALIAS_CALL, IDR_ALIAS_CALL_BAR, IDR_ALIAS_RET,
                          IDR_ALIAS_RET_BAR})
                    {
                        addGlobalDiag(plainMatrices[slot].get());
                    }
                }
            }
        }
    }

    void initialize() override
    {
        setupGraphNodesMaps();
        if (!LAGraphToSVFNodes.empty())
            setup();
        yetToBeSolved = true;
    }

    void solve() override
    {
        initialize();
        if (LAGraphToSVFNodes.empty())
        {
            yetToBeSolved = false;
            worklist.clear();
            return;
        }

        Output = GrBMatrixOwner{&OutputHolder, GrB_Matrix_free};

        IdrGraph input{};
        input.n = LAGraphToSVFNodes.size();
        input.normal = *NormalMatrix.get();

        input.n_bra = gepMaxInd;
        input.open_bra =
            gepMaxInd > 0 ? parenToVec[TermKind::OpenBracket].data() : nullptr;
        input.close_bra =
            gepMaxInd > 0 ? parenToVec[TermKind::CloseBracket].data() : nullptr;

        input.n_par = callMaxFunInd;
        input.open_par = callMaxFunInd > 0
                             ? parenToVec[TermKind::OpenParenthesis].data()
                             : nullptr;
        input.close_par = callMaxFunInd > 0
                              ? parenToVec[TermKind::CloseParenthesis].data()
                              : nullptr;

        std::unique_ptr<OwnedIdrGrammar> customGrammar;
        const IdrGrammar* customGrammarPtr = nullptr;

        if (useCustomGrammar())
        {
            input.n_plain = static_cast<int64_t>(plainMatricesHolder.size());
            input.plain = plainMatricesHolder.data();

            customGrammar =
                std::make_unique<OwnedIdrGrammar>(buildIdrGrammar());
            customGrammarPtr = &customGrammar->raw;
        }
        else
        {
            input.n_plain = 0;
            input.plain = nullptr;
        }

        checkResult(idr_get_over_approx_custom(Output.get(), &input, idrMethod,
                                               customGrammarPtr, nullptr, false,
                                               false),
                    "idr_get_over_approx_custom");

        yetToBeSolved = false;
        worklist.clear();
        convertResults(OutputHolder);
        Output.reset();
    }

private:
    struct OwnedIdrGrammar
    {
        std::vector<LAGraph_rule_EWCNF> rules;
        IdrGrammar raw{};
    };

    static bool useCustomGrammar()
    {
        return Options::Customized();
    }

    static bool shouldDoubleGepBrackets()
    {
        switch (idrMethod)
        {
        case IDR_ALIAS:
        case IDR_ALIAS_PARITY:
        case IDR_ALIAS_PARITY2:
        case IDR_ALIAS_EXCLUDE:
            return false;
        default:
            return true;
        }
    }

    std::unordered_map<int, int> findGepWrappers() const
    {
        std::unordered_map<int, int> wrappers;
        if (!hasAnyBraTerminal() || rawGepMaxInd_ == 0)
            return wrappers;

        std::unordered_map<int, std::vector<int>> singleRhsByLhs;
        std::unordered_set<int> nonUnitLhs;
        nonUnitLhs.insert(grammar->getStartKind());

        for (const auto& prod : grammar->getEpsilonProds())
            nonUnitLhs.insert(grammar->getLHSSymbol(prod).kind);
        for (const auto& [firstRhs, prods] : grammar->getFirstRHSToProds())
            for (const auto& prod : prods)
                nonUnitLhs.insert(prod[0].kind);
        for (const auto& [rhs, prods] : grammar->getSingleRHSToProds())
            for (const auto& prod : prods)
                singleRhsByLhs[prod[0].kind].push_back(prod[1].kind);

        for (const auto& [lhs, rhsList] : singleRhsByLhs)
        {
            if (nonUnitLhs.count(lhs) || rhsList.empty())
                continue;
            int first = rhsList.front();
            if ((first == gepKind_ || first == gepBarKind_) &&
                std::all_of(rhsList.begin(), rhsList.end(),
                            [&](int k) { return k == first; }))
            {
                wrappers[lhs] = first;
            }
        }
        return wrappers;
    }

    [[noreturn]] void rejectGrammar(const std::string& reason,
                                    GrammarBase::Symbol symbol = 0) const
    {
        SVFUtil::errs() << "CFLInterDyckSolver: unsupported custom grammar: "
                        << reason;
        if (symbol.kind != 0)
            SVFUtil::errs()
                << " (symbol " << grammar->kindToStr(symbol.kind) << ")";
        SVFUtil::errs() << '\n';
        std::abort();
    }

    /// Collect sorted attribute sets for every symbol in CFGrammar and verify
    /// that indexed rule families are uniform and complete.
    void analyzeGrammarAttributes()
    {
        GrammarBase::Productions productions;
        for (const auto& prod : grammar->getEpsilonProds())
            productions.insert(prod);
        for (const auto& [rhs, prods] : grammar->getSingleRHSToProds())
            productions.insert(prods.begin(), prods.end());
        for (const auto& [rhs, prods] : grammar->getFirstRHSToProds())
            productions.insert(prods.begin(), prods.end());

        symbolAttributes_.clear();
        for (const auto& prod : productions)
        {
            for (GrammarBase::Symbol symbol : prod)
            {
                if (symbol.variableAttribute != 0)
                    rejectGrammar("unexpanded index variable", symbol);
                symbolAttributes_[symbol.kind].push_back(symbol.attribute);
            }
        }

        for (auto& [kind, attributes] : symbolAttributes_)
        {
            std::sort(attributes.begin(), attributes.end());
            attributes.erase(std::unique(attributes.begin(), attributes.end()),
                             attributes.end());
        }

        std::unordered_map<GrammarBase::Production,
                           std::unordered_set<unsigned>,
                           GrammarBase::SymbolVectorHash>
            families;
        for (const auto& prod : productions)
        {
            GrammarBase::Production shape;
            const std::vector<unsigned>* domain = nullptr;
            unsigned index = 0;
            for (GrammarBase::Symbol symbol : prod)
            {
                const auto& attributes = symbolAttributes_.at(symbol.kind);
                if (attributes.size() != 1 || attributes.front() != 0)
                {
                    if (domain != nullptr &&
                        (*domain != attributes || index != symbol.attribute))
                    {
                        rejectGrammar("indexed symbols in a rule must share "
                                      "identical attribute domains",
                                      symbol);
                    }
                    domain = &attributes;
                    index = symbol.attribute;
                }
                shape.push_back(GrammarBase::Symbol(symbol.kind));
            }
            families[shape].insert(index);
        }

        for (const auto& [shape, indices] : families)
        {
            size_t count = 1;
            for (GrammarBase::Symbol symbol : shape)
                count =
                    std::max(count, symbolAttributes_.at(symbol.kind).size());
            if (indices.size() != count)
            {
                rejectGrammar(
                    "incomplete indexed rule family for its attribute domain",
                    shape.front());
            }
        }
    }

    const std::vector<unsigned>& getDeclaredBraAttrs() const
    {
        static const std::vector<unsigned> empty;
        const std::vector<unsigned>* gepAttrs = nullptr;
        const std::vector<unsigned>* gepBarAttrs = nullptr;

        if (gepKind_ != -1 && symbolAttributes_.count(gepKind_))
            gepAttrs = &symbolAttributes_.at(gepKind_);
        if (gepBarKind_ != -1 && symbolAttributes_.count(gepBarKind_))
            gepBarAttrs = &symbolAttributes_.at(gepBarKind_);

        if (gepAttrs && gepBarAttrs && *gepAttrs != *gepBarAttrs)
            rejectGrammar("gep and gepbar have mismatched attribute domains");

        if (gepAttrs)
            return *gepAttrs;
        if (gepBarAttrs)
            return *gepBarAttrs;
        return empty;
    }

    const std::vector<unsigned>& getDeclaredParAttrs() const
    {
        static const std::vector<unsigned> empty;
        const std::vector<unsigned>* result = nullptr;
        for (int k : {callKind_, retKind_, callBarKind_, retBarKind_})
        {
            if (k != -1 && symbolAttributes_.count(k))
            {
                const auto& attrs = symbolAttributes_.at(k);
                if (result != nullptr && *result != attrs)
                    rejectGrammar("call/ret terminals have mismatched "
                                  "attribute domains");
                result = &attrs;
            }
        }
        return result ? *result : empty;
    }

    bool hasAnyParTerminal() const
    {
        return callKind_ != -1 || callBarKind_ != -1 || retKind_ != -1 ||
               retBarKind_ != -1;
    }

    bool hasAnyBraTerminal() const
    {
        return gepKind_ != -1 || gepBarKind_ != -1;
    }

    bool isParIndexedInGrammar() const
    {
        const auto& attrs = getDeclaredParAttrs();
        return !attrs.empty() && (attrs.size() > 1 || attrs.front() != 0);
    }

    bool isBraIndexedInGrammar() const
    {
        const auto& attrs = getDeclaredBraAttrs();
        return !attrs.empty() && (attrs.size() > 1 || attrs.front() != 0);
    }

    /// Map addr, addrbar, copy, copybar, store, storebar, load, loadbar, vgep,
    /// vgepbar to IdrAliasTerm slots in `plain`. All other ordinary terminals
    /// remain mapped to `normal`.
    void setupPlainTermLayout()
    {
        plainKindToIdx_.clear();
        const auto& terminals = grammar->getTerminals();

        const std::vector<std::pair<std::string, size_t>> plainAliasTerms = {
            {"addr", IDR_ALIAS_ADDR},   {"addrbar", IDR_ALIAS_ADDR_BAR},
            {"copy", IDR_ALIAS_COPY},   {"copybar", IDR_ALIAS_COPY_BAR},
            {"store", IDR_ALIAS_STORE}, {"storebar", IDR_ALIAS_STORE_BAR},
            {"load", IDR_ALIAS_LOAD},   {"loadbar", IDR_ALIAS_LOAD_BAR},
            {"vgep", IDR_ALIAS_VGEP},   {"vgepbar", IDR_ALIAS_VGEP_BAR},
        };

        for (const auto& [name, slot] : plainAliasTerms)
        {
            if (terminals.count(name))
            {
                int kind = grammar->strToKind(name);
                if (symbolAttributes_.count(kind) &&
                    (symbolAttributes_.at(kind).size() > 1 ||
                     symbolAttributes_.at(kind).front() != 0))
                {
                    rejectGrammar("plain alias terminal cannot be indexed",
                                  GrammarBase::Symbol(kind));
                }
                plainKindToIdx_[kind] = slot;
            }
        }
    }

    OwnedIdrGrammar buildIdrGrammar() const
    {
        OwnedIdrGrammar out;

        const bool braIndexed = isBraIndexedInGrammar();
        const bool hasEmptyBraDomain = braIndexed && rawGepMaxInd_ == 0;
        const bool doubleBra = shouldDoubleGepBrackets();
        const int32_t rawBraCount = static_cast<int32_t>(rawGepMaxInd_);
        const std::unordered_map<int, int> gepWrappers =
            doubleBra ? findGepWrappers() : std::unordered_map<int, int>{};

        // Identify all nonterminals that belong to the indexed bracket family
        // (e.g., Gepnonterm_i, Gepnontermbar_i, and any binarized helpers).
        std::unordered_set<int> braIndexedNonTerms;
        if (braIndexed)
        {
            const auto& declaredBra = getDeclaredBraAttrs();
            auto isIndexedWithBraDomain = [&](int kind) {
                auto it = symbolAttributes_.find(kind);
                return it != symbolAttributes_.end() &&
                       it->second == declaredBra;
            };

            std::unordered_set<int> braDomainKinds;
            if (gepKind_ != -1)
                braDomainKinds.insert(gepKind_);
            if (gepBarKind_ != -1)
                braDomainKinds.insert(gepBarKind_);

            bool changed = true;
            while (changed)
            {
                changed = false;
                auto checkProd = [&](const GrammarBase::Production& prod) {
                    bool hasBra = false;
                    for (GrammarBase::Symbol sym : prod)
                    {
                        if (braDomainKinds.count(sym.kind))
                        {
                            hasBra = true;
                            break;
                        }
                    }
                    if (!hasBra)
                        return;
                    for (GrammarBase::Symbol sym : prod)
                    {
                        if (isIndexedWithBraDomain(sym.kind) &&
                            braDomainKinds.insert(sym.kind).second)
                        {
                            changed = true;
                        }
                    }
                };

                for (const auto& prod : grammar->getEpsilonProds())
                    checkProd(prod);
                for (const auto& [rhs, prods] : grammar->getSingleRHSToProds())
                    for (const auto& prod : prods)
                        checkProd(prod);
                for (const auto& [rhs, prods] : grammar->getFirstRHSToProds())
                    for (const auto& prod : prods)
                        checkProd(prod);
            }

            for (int kind : braDomainKinds)
            {
                if (kind != gepKind_ && kind != gepBarKind_)
                    braIndexedNonTerms.insert(kind);
            }
        }

        auto isDisabledBraSymbol = [&](int kind) -> bool {
            if (!hasEmptyBraDomain)
                return false;
            if ((gepKind_ != -1 && kind == gepKind_) ||
                (gepBarKind_ != -1 && kind == gepBarKind_))
                return true;
            return braIndexedNonTerms.count(kind) > 0;
        };

        // 1. Assign nonterminal IDs: [0 .. nonterms_count - 1]
        //    Start symbol MUST be 0.
        std::unordered_map<int, int32_t> nonTermBaseId;
        std::unordered_map<int, uint32_t> nonTermGroupSize;
        int32_t nextNonTermId = 0;

        auto registerNonTerm = [&](int kind) {
            if (nonTermBaseId.count(kind) || isDisabledBraSymbol(kind))
                return;

            if (gepWrappers.count(kind))
            {
                nonTermBaseId[kind] = nextNonTermId;
                nonTermGroupSize[kind] = static_cast<uint32_t>(rawBraCount);
                nextNonTermId += 2 * rawBraCount;
                return;
            }

            uint32_t count = 1;
            if (braIndexedNonTerms.count(kind))
            {
                count = static_cast<uint32_t>(rawBraCount);
            }
            else
            {
                auto attrIt = symbolAttributes_.find(kind);
                if (attrIt != symbolAttributes_.end() &&
                    !attrIt->second.empty())
                    count = static_cast<uint32_t>(attrIt->second.size());
            }

            nonTermBaseId[kind] = nextNonTermId;
            nonTermGroupSize[kind] = count;
            nextNonTermId += static_cast<int32_t>(count);
        };

        registerNonTerm(grammar->getStartKind());
        for (const auto& [name, kind] : grammar->getNonterminals())
            registerNonTerm(kind);

        // Helper epsilon nonterminal for unit nonterminal productions A -> B
        int32_t identityNonTerm = -1;
        bool needIdentity = false;
        for (const auto& [rhs, prods] : grammar->getSingleRHSToProds())
        {
            for (const auto& prod : prods)
            {
                if (!isDisabledBraSymbol(prod[0].kind) &&
                    !isDisabledBraSymbol(prod[1].kind) &&
                    nonTermBaseId.count(prod[1].kind))
                {
                    needIdentity = true;
                }
            }
        }
        if (needIdentity)
        {
            identityNonTerm = nextNonTermId++;
            out.rules.push_back({identityNonTerm, -1, -1, 0, 0, nullptr});
        }

        const int32_t nontermsCount = nextNonTermId;
        out.raw.nonterms_count = nontermsCount;

        // 2. Terminal layout:
        //    [0 .. n_par - 1]                              -> open_par
        //    [n_par .. 2*n_par - 1]                        -> close_par
        //    [2*n_par .. 2*n_par + n_bra - 1]              -> open_bra
        //    [2*n_par + n_bra .. 2*n_par + 2*n_bra - 1]    -> close_bra
        //    [2*(n_par + n_bra)]                           -> normal
        //    [2*(n_par + n_bra) + 1 .. + n_plain]          ->
        //    plain[0..n_plain-1]
        const int32_t nPar = static_cast<int32_t>(callMaxFunInd);
        const int32_t nBra = static_cast<int32_t>(gepMaxInd);
        const int32_t nPlain = static_cast<int32_t>(plainMatricesHolder.size());

        const int32_t openBraBase = nontermsCount + 2 * nPar;
        const int32_t closeBraBase = nontermsCount + 2 * nPar + nBra;
        const int32_t normalTermId = nontermsCount + 2 * nPar + 2 * nBra;
        const int32_t plainBase = normalTermId + 1;

        out.raw.terms_count = 2 * nPar + 2 * nBra + 1 + nPlain;

        // Helper to resolve any SVF symbol kind into EWCNF symbol ID + index
        // info
        auto resolveSymbol = [&](int svfKind, uint8_t indexBit,
                                 uint32_t& ruleIndexedCount,
                                 uint8_t& ruleIndexedMask) -> int32_t {
            auto applyGroup = [&](uint32_t groupSize) {
                if (groupSize > 1)
                {
                    assert((ruleIndexedCount <= 1 ||
                            ruleIndexedCount == groupSize) &&
                           "Mismatched indexed group sizes in rule");
                    ruleIndexedCount = groupSize;
                    ruleIndexedMask |= indexBit;
                }
            };

            if (doubleBra && gepWrappers.count(svfKind))
            {
                if (rawBraCount > 1)
                    applyGroup(static_cast<uint32_t>(rawBraCount));
                int32_t base = nonTermBaseId.at(svfKind);
                return (indexBit == LAGraph_EWNCF_INDEX_PROD_B)
                           ? (base + rawBraCount)
                           : base;
            }

            if (nonTermBaseId.count(svfKind))
            {
                applyGroup(nonTermGroupSize.at(svfKind));
                return nonTermBaseId.at(svfKind);
            }

            if (callKind_ != -1 && svfKind == callKind_)
            {
                return plainBase + static_cast<int32_t>(IDR_ALIAS_CALL);
            }

            if (callBarKind_ != -1 && svfKind == callBarKind_)
            {
                return plainBase + static_cast<int32_t>(IDR_ALIAS_CALL_BAR);
            }

            if (retKind_ != -1 && svfKind == retKind_)
            {
                return plainBase + static_cast<int32_t>(IDR_ALIAS_RET);
            }

            if (retBarKind_ != -1 && svfKind == retBarKind_)
            {
                return plainBase + static_cast<int32_t>(IDR_ALIAS_RET_BAR);
            }

            if (gepKind_ != -1 && svfKind == gepKind_)
            {
                if (doubleBra)
                {
                    rejectGrammar(
                        "gep terminal must only appear in dedicated "
                        "unit wrapper productions when doubling brackets",
                        GrammarBase::Symbol(svfKind));
                }
                if (braIndexed)
                    applyGroup(static_cast<uint32_t>(gepMaxInd));
                return openBraBase;
            }

            if (gepBarKind_ != -1 && svfKind == gepBarKind_)
            {
                if (doubleBra)
                {
                    rejectGrammar(
                        "gepbar terminal must only appear in dedicated "
                        "unit wrapper productions when doubling brackets",
                        GrammarBase::Symbol(svfKind));
                }
                if (braIndexed)
                    applyGroup(static_cast<uint32_t>(gepMaxInd));
                return closeBraBase;
            }

            auto plainIt = plainKindToIdx_.find(svfKind);
            if (plainIt != plainKindToIdx_.end())
            {
                return plainBase + static_cast<int32_t>(plainIt->second);
            }

            // All other ordinary terminals map to `normal`.
            return normalTermId;
        };

        // 3. Emit deduplicated productions in EWCNF format
        struct RawRuleKey
        {
            int32_t lhs;
            int32_t a;
            int32_t b;
            bool operator==(const RawRuleKey& o) const
            {
                return lhs == o.lhs && a == o.a && b == o.b;
            }
        };
        struct RawRuleKeyHash
        {
            size_t operator()(const RawRuleKey& k) const
            {
                return std::hash<int32_t>{}(k.lhs) ^
                       (std::hash<int32_t>{}(k.a) << 1) ^
                       (std::hash<int32_t>{}(k.b) << 2);
            }
        };
        std::unordered_set<RawRuleKey, RawRuleKeyHash> emitted;

        auto addRule = [&](int32_t lhs, int32_t prodA, int32_t prodB,
                           uint32_t idxCount, uint8_t idxMask) {
            if (!emitted.insert({lhs, prodA, prodB}).second)
                return;
            if (idxCount <= 1)
            {
                idxCount = 0;
                idxMask = 0;
            }
            out.rules.push_back(
                {lhs, prodA, prodB, idxCount, idxMask, nullptr});
        };

        // A -> eps
        for (const auto& prod : grammar->getEpsilonProds())
        {
            int lhsKind = grammar->getLHSSymbol(prod).kind;
            if (isDisabledBraSymbol(lhsKind))
                continue;

            uint32_t idxCount = 0;
            uint8_t idxMask = 0;
            int32_t lhs = resolveSymbol(lhsKind, LAGraph_EWNCF_INDEX_NONTERM,
                                        idxCount, idxMask);
            addRule(lhs, -1, -1, idxCount, idxMask);
        }

        // A -> X
        for (const auto& [rhs, prods] : grammar->getSingleRHSToProds())
        {
            for (const auto& prod : prods)
            {
                int lhsKind = prod[0].kind;
                int rhsKind = prod[1].kind;
                if (isDisabledBraSymbol(lhsKind) ||
                    isDisabledBraSymbol(rhsKind))
                    continue;

                if (doubleBra && gepWrappers.count(lhsKind))
                {
                    int32_t base = nonTermBaseId.at(lhsKind);
                    uint32_t idxCount = (rawBraCount > 1)
                                            ? static_cast<uint32_t>(rawBraCount)
                                            : 0;
                    uint8_t idxMask = (rawBraCount > 1)
                                          ? (LAGraph_EWNCF_INDEX_NONTERM |
                                             LAGraph_EWNCF_INDEX_PROD_A)
                                          : 0;
                    int32_t leftTerm = (rhsKind == gepKind_)
                                           ? openBraBase
                                           : (openBraBase + rawBraCount);
                    int32_t rightTerm = (rhsKind == gepKind_)
                                            ? (closeBraBase + rawBraCount)
                                            : closeBraBase;
                    addRule(base, leftTerm, -1, idxCount, idxMask);
                    addRule(base + rawBraCount, rightTerm, -1, idxCount,
                            idxMask);
                    continue;
                }

                if (doubleBra && gepWrappers.count(rhsKind))
                {
                    rejectGrammar("unit chain rule referencing a gep wrapper "
                                  "is not supported when doubling brackets",
                                  prod[1]);
                }

                uint32_t idxCount = 0;
                uint8_t idxMask = 0;
                int32_t lhs = resolveSymbol(
                    lhsKind, LAGraph_EWNCF_INDEX_NONTERM, idxCount, idxMask);

                if (rhsKind == epsilonKind_)
                {
                    addRule(lhs, -1, -1, idxCount, idxMask);
                    continue;
                }

                int32_t prodA = resolveSymbol(
                    rhsKind, LAGraph_EWNCF_INDEX_PROD_A, idxCount, idxMask);
                int32_t prodB = -1;

                if (nonTermBaseId.count(rhsKind))
                    prodB = identityNonTerm;

                addRule(lhs, prodA, prodB, idxCount, idxMask);
            }
        }

        // A -> X Y
        for (const auto& [firstRhs, prods] : grammar->getFirstRHSToProds())
        {
            for (const auto& prod : prods)
            {
                if (isDisabledBraSymbol(prod[0].kind) ||
                    isDisabledBraSymbol(prod[1].kind) ||
                    isDisabledBraSymbol(prod[2].kind))
                    continue;

                uint32_t idxCount = 0;
                uint8_t idxMask = 0;
                int32_t lhs =
                    resolveSymbol(prod[0].kind, LAGraph_EWNCF_INDEX_NONTERM,
                                  idxCount, idxMask);
                int32_t prodA =
                    resolveSymbol(prod[1].kind, LAGraph_EWNCF_INDEX_PROD_A,
                                  idxCount, idxMask);
                int32_t prodB =
                    resolveSymbol(prod[2].kind, LAGraph_EWNCF_INDEX_PROD_B,
                                  idxCount, idxMask);

                addRule(lhs, prodA, prodB, idxCount, idxMask);
            }
        }

        out.raw.rules_count = static_cast<int64_t>(out.rules.size());
        out.raw.rules = out.rules.data();
        return out;
    }

    static void checkResult(GrB_Info result, const char* operation)
    {
        if (result == GrB_SUCCESS)
            return;

        SVFUtil::errs() << "GraphBLAS operation '" << operation
                        << "' failed with status " << result << '\n';
        std::abort();
    }

    bool yetToBeSolved = false;
    const PAG* pag_ = nullptr;
    std::unordered_set<int> copyKinds_;
    std::unordered_set<int> bracketKinds;
    int callKind_;
    int callBarKind_;
    int retKind_;
    int retBarKind_;
    int gepKind_;
    int gepBarKind_;
    int epsilonKind_ = -1;
    size_t callMaxFunInd = 0;
    size_t rawGepMaxInd_ = 0;
    size_t gepMaxInd = 0;
    size_t nextCallContextId_ = 0;
    std::unordered_map<const CallICFGNode*, CFGrammar::Attribute>
        indCallContextMap_;

    // Custom grammar symbol/attribute mappings
    std::unordered_map<int, std::vector<unsigned>> symbolAttributes_;
    std::unordered_map<unsigned, size_t> braAttrToIdx_;
    std::unordered_map<unsigned, size_t> parAttrToIdx_;
    std::unordered_map<int, size_t> plainKindToIdx_;

    using GrBMatrixOwner =
        std::unique_ptr<GrB_Matrix, GrB_Info (*)(GrB_Matrix* mat)>;
    using GrBMatrixArray = std::vector<GrBMatrixOwner>;

    std::vector<NodeID> LAGraphToSVFNodes;
    std::vector<int> SVFToLAGraphNodes;

    GrB_Matrix NormalMatrixHolder = nullptr;
    GrB_Matrix OutputHolder = nullptr;
    std::unordered_map<TermKind, std::vector<GrB_Matrix>> parenToVec;

    GrBMatrixOwner NormalMatrix;
    GrBMatrixOwner Output;
    std::unordered_map<TermKind, GrBMatrixArray> TermToMatrix;

    std::vector<GrB_Matrix> plainMatricesHolder;
    GrBMatrixArray plainMatrices;
};
} // namespace SVF
#endif
