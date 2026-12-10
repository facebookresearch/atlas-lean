# Flow decompositions with weights in a set

For `U : Set ℕ`, the flow `f` has a flow
decomposition into `k` paths with weights in `U` when `IsFlowDecomposition tail head s t f p w`
holds for some arc lists `p : Fin k → List E` and some weights `w : Fin k → ℕ` with `w i ∈ U` for
every `i`.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), Section 6, problem U-k-Flow Decomposition.
