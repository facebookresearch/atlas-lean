# Flow graph

`IsFlowGraph f` means that `f` is nonnegative, that the arc relation
`IsEdge f` has no directed cycle (no vertex `v` with `Relation.TransGen (IsEdge f) v v`), and
that every vertex `v` with `inflow f v ≠ 0` and `outflow f v ≠ 0` satisfies conservation,
`inflow f v = outflow f v`. A source is a vertex with `inflow f v = 0` and a sink is a vertex
with `outflow f v = 0`.

## Sources

- Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu, "Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372, Section 2.
