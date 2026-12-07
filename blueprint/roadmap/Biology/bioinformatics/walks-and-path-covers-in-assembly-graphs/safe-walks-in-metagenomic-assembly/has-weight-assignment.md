# Weight assignments for prescribed paths

The arc lists `p : Fin k → List E` have a weight
assignment for the flow `f` when `IsFlowDecomposition tail head s t f p w` holds for some weights
`w : Fin k → ℕ`.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), Section 7, problem k-Flow Weight Assignment.
