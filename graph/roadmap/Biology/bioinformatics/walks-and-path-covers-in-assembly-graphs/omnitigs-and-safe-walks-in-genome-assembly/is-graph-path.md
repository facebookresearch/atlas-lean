# Path of a flow graph

`IsGraphPath f p` means that every pair of consecutive entries
of the list `p` is an arc, `List.IsChain (IsEdge f) p`.

## Sources

- Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu, "Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372, Section 2.
