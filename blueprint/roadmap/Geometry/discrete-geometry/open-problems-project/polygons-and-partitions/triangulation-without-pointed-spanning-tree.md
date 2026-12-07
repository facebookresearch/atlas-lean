# A triangulation without a pointed spanning tree

There exist a finite set $S$ of planar points in general position (no three collinear) and a straight-line triangulation of $S$ having no pointed spanning tree as a subgraph. Here a triangulation is a maximal plane straight-line graph on $S$. The conclusion concerns trees with vertex set $S$ and edges chosen from that triangulation, with no change to the drawing.

## Depends on

- [Sets with no three collinear points](../../part-01/convex-and-general-position-of-point-sets/non-trilinear.md).
- [Straight-line triangulation of a planar point set](../../../../ComputerScience/computational-geometry/delaunay-triangulations/delaunay-triangulation.md) (only the underlying triangulation, not the Delaunay condition).
- [Pointed plane straight-line graphs](pointed-plane-straight-line-graphs.md) (including the pointed spanning tree condition).

## Proof depends on

- [Three-ray obstruction to pointedness](three-ray-obstruction-to-pointedness.md).
- [Pointed spanning subgraphs of the cage graph](pointed-spanning-subgraphs-of-the-cage-graph.md).

## Proof sketch

Aichholzer, Huemer and Krasser use a six-vertex bird graph with no pointed spanning tree (Lemma 2) to build a triangulated cage. In a connected pointed spanning subgraph of the cage, at least one of its two designated boundary vertices must be incident to an interior cage edge (Lemma 3). The authors arrange cages into wings and place three wings around a common vertex. In one wing a proposed pointed spanning tree must omit every edge of that wing incident to the common vertex: choosing an edge in each of the three wings violates pointedness there. In that wing the cage constraints successively force other incident edges. The four additional vertices near its designated vertex $c$ cannot then use their connections to the wing's outer vertices without violating those constraints or pointedness. Connectivity forces the three edges of their 3-star, which violates pointedness at its center. This obstruction is internal to the construction and remains after completion to a triangulation (Theorem 4, Figures 4–5). The authors describe a construction on 124 points.

## Sources

- O. Aichholzer, C. Huemer and H. Krasser, [*Triangulations without pointed spanning trees*](https://doi.org/10.1016/j.comgeo.2007.07.006), [author copy](https://publications.ist.tugraz.at/files/publications/geometry_old/ahk-twpst-07.pdf): §1, pp. 2–3 for the conjecture and point count; §2, pp. 3–4 for Lemmas 2–3 and pp. 5–6 for Theorem 4.
