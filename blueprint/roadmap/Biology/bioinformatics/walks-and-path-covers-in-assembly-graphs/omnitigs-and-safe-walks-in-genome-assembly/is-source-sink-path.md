# Source-to-sink path

`IsSourceSinkPath f p` means that `p` has at least two vertices,
that it is a path of the flow graph (`IsGraphPath f p`), that its first vertex `s` has
`inflow f s = 0`, and that its last vertex `t` has `outflow f t = 0`.

## Sources

- Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu, "Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372, Sections 1 and 2.
