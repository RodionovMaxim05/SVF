#ifndef INCLUDE_CFL_InterleavedDyckSolver_H_
#define INCLUDE_CFL_InterleavedDyckSolver_H_

#include "CFL/CFGrammar.h"
#include "CFL/CFLSolver.h"
#include "Graphs/CFLGraph.h"
#include "LAGraph.h"
#include "MemoryModel/PointerAnalysisImpl.h"
#include "Util/SVFUtil.h"
#include "cfl_idr.h"

namespace SVF
{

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
    void setMaxInds()
    {
        for (const auto& edgeIt : graph->getCFLEdges())
        {
            auto edgeKind = edgeIt->getEdgeKindWithMask();
            auto attr = static_cast<size_t>(edgeIt->getEdgeAttri());
            if ((callKind_ != -1 && edgeKind == callKind_) ||
                (retKind_ != -1 && edgeKind == retKind_) ||
                (callBarKind_ != -1 && edgeKind == callBarKind_) ||
                (retBarKind_ != -1 && edgeKind == retBarKind_))
            {
                callMaxFunInd = std::max<size_t>(attr + 1, callMaxFunInd);
            }
            else if ((gepKind_ != -1 && edgeKind == gepKind_) ||
                     (gepBarKind_ != -1 && edgeKind == gepBarKind_))
            {
                gepMaxInd = std::max<size_t>(attr + 1, gepMaxInd);
            }
        }

        callMaxFunInd = std::max<size_t>(callMaxFunInd, nextCallContextId_);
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
        if (callKind_ == -1)
            return;

        CFGrammar::Attribute attr = getOrCreateIndCallContext(cs);
        CFGrammar::Kind attrCallKind =
            CFGrammar::getAttributedKind(attr, callKind_);

        CFLNode* srcNode = graph->getGNode(src);
        CFLNode* dstNode = graph->getGNode(dst);
        if (graph->hasEdge(srcNode, dstNode, attrCallKind) != nullptr)
            return;

        if (const CFLEdge* edge =
                graph->addCFLEdge(srcNode, dstNode, attrCallKind))
            pushIntoWorklist(edge);
    }

    /// Add a context-sensitive return edge from a callee return node to a
    /// callsite return node
    void addIndRetEdge(NodeID src, NodeID dst, const CallICFGNode* cs)
    {
        if (retKind_ == -1)
            return;

        CFGrammar::Attribute attr = getOrCreateIndCallContext(cs);
        CFGrammar::Kind attrRetKind =
            CFGrammar::getAttributedKind(attr, retKind_);

        CFLNode* srcNode = graph->getGNode(src);
        CFLNode* dstNode = graph->getGNode(dst);
        if (graph->hasEdge(srcNode, dstNode, attrRetKind) != nullptr)
            return;

        if (const CFLEdge* edge =
                graph->addCFLEdge(srcNode, dstNode, attrRetKind))
            pushIntoWorklist(edge);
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
        Output.reset();
        NormalMatrix.reset();
    }

    void setupGraphNodesMaps()
    {
        SVFToLAGraphNodes.clear();
        LAGraphToSVFNodes.clear();
        int idx = 0;
        for (const auto& [nodeID, node] : *graph)
        {
            SVFToLAGraphNodes[nodeID] = idx;
            LAGraphToSVFNodes[idx++] = nodeID;
        }
    }

    void setup()
    {
        reset();
        setMaxInds();
        auto nodeNum = LAGraphToSVFNodes.size();
        NormalMatrix = GrBMatrixOwner{&NormalMatrixHolder, GrB_Matrix_free};
        checkResult(
            GrB_Matrix_new(NormalMatrix.get(), GrB_BOOL, nodeNum, nodeNum),
            "GrB_Matrix_new");

        parenToVec = {
            {TermKind::OpenParenthesis, std::vector<GrB_Matrix>(callMaxFunInd)},
            {TermKind::CloseParenthesis,
             std::vector<GrB_Matrix>(callMaxFunInd)},
            {TermKind::OpenBracket, std::vector<GrB_Matrix>(gepMaxInd)},
            {TermKind::CloseBracket, std::vector<GrB_Matrix>(gepMaxInd)},
        };

        for (unsigned i = 0; i < callMaxFunInd; ++i)
        {
            std::unordered_set parenthesis{TermKind::OpenParenthesis,
                                           TermKind::CloseParenthesis};
            for (auto parenthesisKind : parenthesis)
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
            std::unordered_set brackets{TermKind::OpenBracket,
                                        TermKind::CloseBracket};
            for (auto bracketKind : brackets)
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
            auto srcId = SVFToLAGraphNodes.at(edgeIt->getSrcID());
            auto dstId = SVFToLAGraphNodes.at(edgeIt->getDstID());
            if ((callKind_ != -1 && edgeKind == callKind_) ||
                (retKind_ != -1 && edgeKind == retKind_))
            {
                callOrRetEdges[srcId].insert(dstId);
            }
        }

        for (auto& edgeIt : graph->getCFLEdges())
        {
            auto edgeKind = edgeIt->getEdgeKindWithMask();
            auto srcId = SVFToLAGraphNodes.at(edgeIt->getSrcID());
            auto dstId = SVFToLAGraphNodes.at(edgeIt->getDstID());

            auto attribute = edgeIt->getEdgeAttri();
            if (copyKinds_.count(edgeKind) == 0 &&
                bracketKinds.count(edgeKind) == 0)
            {
                continue;
            }
            if (bracketKinds.count(edgeKind) == 0 ||
                (((gepKind_ != -1 && edgeKind == gepKind_) ||
                  (gepBarKind_ != -1 && edgeKind == gepBarKind_)) &&
                 (attribute == 0 || unsigned(attribute) >= gepMaxInd)))
            {
                if ((callOrRetEdges.count(srcId) > 0 &&
                     callOrRetEdges[srcId].count(dstId) > 0) ||
                    (callOrRetEdges.count(dstId) > 0 &&
                     callOrRetEdges[dstId].count(srcId) > 0))
                {
                    continue;
                }

                checkResult(GrB_Matrix_setElement_BOOL(*NormalMatrix, true,
                                                       srcId, dstId),
                            "GrB_Matrix_setElement_BOOL");
                checkResult(GrB_Matrix_setElement_BOOL(*NormalMatrix, true,
                                                       dstId, srcId),
                            "GrB_Matrix_setElement_BOOL");
                continue;
            }

            if (callKind_ != -1 && edgeKind == callKind_)
            {
                GrB_Matrix* curTermMatrix =
                    TermToMatrix[TermKind::OpenParenthesis][attribute].get();
                checkResult(GrB_Matrix_setElement_BOOL(*curTermMatrix, true,
                                                       srcId, dstId),
                            "GrB_Matrix_setElement_BOOL");

                GrB_Matrix* callBarTermMatrix =
                    TermToMatrix[TermKind::CloseParenthesis][attribute].get();
                checkResult(GrB_Matrix_setElement_BOOL(*callBarTermMatrix, true,
                                                       dstId, srcId),
                            "GrB_Matrix_setElement_BOOL");
            }
            else if (retKind_ != -1 && edgeKind == retKind_)
            {
                GrB_Matrix* curTermMatrix =
                    TermToMatrix[TermKind::CloseParenthesis][attribute].get();
                checkResult(GrB_Matrix_setElement_BOOL(*curTermMatrix, true,
                                                       srcId, dstId),
                            "GrB_Matrix_setElement_BOOL");

                GrB_Matrix* retBarTermMatrix =
                    TermToMatrix[TermKind::OpenParenthesis][attribute].get();
                checkResult(GrB_Matrix_setElement_BOOL(*retBarTermMatrix, true,
                                                       dstId, srcId),
                            "GrB_Matrix_setElement_BOOL");
            }
            else if ((gepKind_ != -1 && edgeKind == gepKind_) ||
                     (gepBarKind_ != -1 && edgeKind == gepBarKind_))
            {
                if (gepBarKind_ != -1 && edgeKind == gepBarKind_)
                    std::swap(srcId, dstId);

                GrB_Matrix* gepTermMatrix =
                    TermToMatrix[TermKind::OpenBracket][attribute].get();
                checkResult(GrB_Matrix_setElement_BOOL(*gepTermMatrix, true,
                                                       srcId, dstId),
                            "GrB_Matrix_setElement_BOOL");
                GrB_Matrix* gepBarTermMatrix =
                    TermToMatrix[TermKind::CloseBracket][attribute].get();
                checkResult(GrB_Matrix_setElement_BOOL(*gepBarTermMatrix, true,
                                                       dstId, srcId),
                            "GrB_Matrix_setElement_BOOL");
            }
            else
            {
                assert(false && "unreachable");
            }
        }

        if (pag_ != nullptr && callMaxFunInd > 0)
        {
            int addrKind = grammar->getTerminals().count("addr")
                               ? grammar->strToKind("addr")
                               : -1;
            std::unordered_set<int> globalLAGraphNodes;

            for (const auto& [svfNodeId, laNodeId] : SVFToLAGraphNodes)
            {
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
                                auto it =
                                    SVFToLAGraphNodes.find(outEdge->getDstID());
                                if (it != SVFToLAGraphNodes.end())
                                {
                                    globalLAGraphNodes.insert(it->second);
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

            // Hang loops OpenParenthesis[i](u, u) and CloseParenthesis[i](u,u)
            // for all i in [0, callMaxFunInd)
            for (unsigned i = 0; i < callMaxFunInd; ++i)
            {
                GrB_Matrix* openParMat =
                    TermToMatrix[TermKind::OpenParenthesis][i].get();
                GrB_Matrix* closeParMat =
                    TermToMatrix[TermKind::CloseParenthesis][i].get();

                for (int u : globalLAGraphNodes)
                {
                    checkResult(
                        GrB_Matrix_setElement_BOOL(*openParMat, true, u, u),
                        "GrB_Matrix_setElement_BOOL");
                    checkResult(
                        GrB_Matrix_setElement_BOOL(*closeParMat, true, u, u),
                        "GrB_Matrix_setElement_BOOL");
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
        input.open_bra = parenToVec[TermKind::OpenBracket].data();
        input.close_bra = parenToVec[TermKind::CloseBracket].data();

        input.n_par = callMaxFunInd;
        input.open_par = parenToVec[TermKind::OpenParenthesis].data();
        input.close_par = parenToVec[TermKind::CloseParenthesis].data();

        checkResult(idr_get_over_approx(Output.get(), &input, IDR_ALIAS, NULL,
                                        false, false),
                    "idr_get_over_approx");

        yetToBeSolved = false;
        worklist.clear();
        convertResults(OutputHolder);
        Output.reset();
    }

private:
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
    size_t callMaxFunInd = 0;
    size_t gepMaxInd = 0;
    size_t nextCallContextId_ = 0;
    std::unordered_map<const CallICFGNode*, CFGrammar::Attribute>
        indCallContextMap_;
    using GrBMatrixOwner =
        std::unique_ptr<GrB_Matrix, GrB_Info (*)(GrB_Matrix* mat)>;
    using GrBMatrixArray = std::vector<GrBMatrixOwner>;

    std::unordered_map<int, int> LAGraphToSVFNodes;
    std::unordered_map<int, int> SVFToLAGraphNodes;

    GrB_Matrix NormalMatrixHolder = nullptr;
    GrB_Matrix OutputHolder = nullptr;
    std::unordered_map<TermKind, std::vector<GrB_Matrix>> parenToVec;

    GrBMatrixOwner NormalMatrix;
    GrBMatrixOwner Output;
    std::unordered_map<TermKind, GrBMatrixArray> TermToMatrix;
};
} // namespace SVF
#endif
