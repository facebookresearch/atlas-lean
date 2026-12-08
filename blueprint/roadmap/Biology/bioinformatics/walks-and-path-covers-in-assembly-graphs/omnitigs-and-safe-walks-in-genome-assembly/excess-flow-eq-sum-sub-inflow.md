# Excess flow as arc flow minus internal inflow

Let `f` be a flow graph and let `P` be a
path of `f` with at least two vertices. Then the excess flow of `P` equals the sum of `f u v`
over the pairs `(u, v)` of consecutive vertices of `P` minus the sum of the inflows of the
internal vertices of `P`, the entries of `P.tail.dropLast`.

## Sources

- Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu, "Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372, Section 3, Remark 1.
