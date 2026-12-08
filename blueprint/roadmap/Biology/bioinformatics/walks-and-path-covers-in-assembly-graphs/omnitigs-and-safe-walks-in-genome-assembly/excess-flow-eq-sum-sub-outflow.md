# Excess flow as arc flow minus internal outflow

For every function `f : V → V → ℝ` and
every list `P` with at least two vertices, the excess flow of `P` equals the sum of
`f u v` over the pairs `(u, v)` of consecutive vertices of `P` minus the sum of the outflows of
the internal vertices of `P`, the entries of `P.tail.dropLast`.

## Sources

- Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu, "Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372, Section 3, Remark 1.
