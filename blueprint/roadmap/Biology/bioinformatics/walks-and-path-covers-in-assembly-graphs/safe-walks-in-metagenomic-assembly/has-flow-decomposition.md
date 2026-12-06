# Flow decompositions into at most `k` paths

The flow `f` has a flow decomposition into at
most `k` paths when `IsFlowDecomposition tail head s t f p w` holds for some `j ≤ k`, some arc lists
`p : Fin j → List E` and some weights `w : Fin j → ℕ`.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), Section 1, problem k-Flow Decomposition.
