# Edge on a vertex set

For a finite vertex set `t` and an unordered pair `e : Sym2 V`,
`IsEdgeOn t e` holds when `e` is not a loop and both endpoints of `e` belong to `t`. The edges
of a triangle `t` are the pairs `e` with `IsEdgeOn t e`.

## Sources

- D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010), Section 2.1 (edges of triangles in the definition of a triangle-path).
