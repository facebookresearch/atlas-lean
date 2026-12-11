# Triangle-path

For a simple graph `H`, a natural number `k` and a sequence
`T : Fin (k + 1) → Finset V` of `k + 1` finite vertex sets, `H.IsTrianglePath T` holds when

* each `T i` is a triangle of `H`, that is, `H.IsNClique 3 (T i)`;
* `SharesOneEdge (T i) (T j)` whenever `j = i + 1`;
* `SharesNoEdge (T i) (T j)` whenever `i + 1 < j`.

## Sources

- D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010), Section 2.1 (definition of a triangle-path, there indexed `T₁, …, Tₖ`).
