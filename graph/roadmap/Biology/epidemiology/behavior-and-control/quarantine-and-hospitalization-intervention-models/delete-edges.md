# Edge-deleted infection-rate matrix

For a set `P` of directed edges, where the pair
`(j, i)` is the edge from node `j` to node `i` with rate `B i j`, `deleteEdges B P` is the
matrix `B₋ₚ` whose `(i, j)` entry is `0` if `(j, i) ∈ P` and `B i j` otherwise.

## Sources

- Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for Minimizing Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 5, definition of `B₋ₚ` before Theorem 5.1.
