# A flow decomposition carrying little weight along a path

Let `f` be a flow graph and let
`P` be a path of `f` with at least two vertices. Then some flow decomposition `D` of `f` has
`throughWeight D P ≤ max (excessFlow f P) 0`: the decomposition paths containing `P` carry total
weight at most the excess flow of `P`, or `0` when the excess flow is negative.

## Sources

- Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu, "Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372, Section 3, Theorem 1 and its proof.
