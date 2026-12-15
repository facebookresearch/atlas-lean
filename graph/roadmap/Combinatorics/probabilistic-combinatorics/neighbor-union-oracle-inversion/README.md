# Reconstructing right-neighborhood multiplicities

In a bipartite graph, a coverage query selects a subset of the left vertices and counts the right
vertices adjacent to at least one selected vertex. A right vertex with two selected neighbors is
counted only once. The reconstruction problem asks how many right vertices have each exact
neighborhood, not which vertices they are. Isolated right vertices never contribute to a coverage
answer, so the reconstruction also uses the total number of right vertices.

- [Labeled subset coverage](cover.md)
- [Right signature multiplicity](hist.md)
- [The full coverage oracle determines every signature count](recover.md)
