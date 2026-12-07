# Flow decomposition

A flow decomposition of `f` is a finite set `paths` of lists of
vertices together with a weight function `weight` such that every member of `paths` is a
source-to-sink path (`IsSourceSinkPath f`) of positive weight and, for every pair `(u, v)`,
`f u v` is the sum of `weight p` over the members `p` of `paths` with `(u, v) ∈ edges p`.

## Sources

- Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu, "Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372, Sections 1 and 2.
