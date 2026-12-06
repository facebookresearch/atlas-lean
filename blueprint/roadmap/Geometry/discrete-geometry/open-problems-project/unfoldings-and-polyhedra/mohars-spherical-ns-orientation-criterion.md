# Mohar's spherical NS-orientation criterion

A finite graph with a fixed 2-cell embedding in the sphere admits an NS-orientation if and only if its odd-vertex cofacial graph has a perfect matching (a set of disjoint edges covering all its vertices). This is the spherical case of Mohar's Corollary 2.3, which states the equivalence for 2-cell embeddings in the plane or the 2-sphere. Loops and parallel edges are allowed in the embedded graph, and a facial walk can repeat vertices or edges.

## The question as posed and settled

[TOPP 32, *Bar-Magnet Polyhedra*](https://topp.openproblem.net/p32) asked which 3-connected planar graphs admit alternating orientations in their polyhedral cyclic orders. Assigning opposite magnetic poles to the two ends of a bar is exactly orienting its edge, once a common convention for the poles is fixed. The alternation of poles around each vertex is therefore the NS condition. Applying the criterion to the polyhedral embedding answers the original question. TOPP records it as settled by Mohar in April 2004. The matching-only criterion is not the assertion of Theorem 2.2 on arbitrary surfaces: there the chosen perfect matching must admit an orientably partitionable extension of the map on the same surface.

## Depends on

- [Spherical maps and facial walks](spherical-maps-and-facial-walks.md)
- [NS-orientations of spherical maps](ns-orientations-of-spherical-maps.md)
- [Odd-vertex cofacial graph](odd-vertex-cofacial-graph.md)
- [Perfect matching by endpoint incidences](../../../../GraphTheory/matchings-and-flows/matching-polytope/is-labelled-perfect-matching.md): here the edge set is that of a simple graph, with one incidence in the matching at each vertex.

## Proof depends on

- [Jordan curve separation](../../../../Topology/not-yet-classified/jordan-curve-separation.md): a simple cycle in the geometric dual of a spherical map separates the sphere, by applying plane separation after removing a point off the curve.

## Proof outline

**Necessity.** Traverse a facial walk and mark whether each oriented edge agrees with the traversal. The mark changes at a corner exactly when the two edge ends at that corner are both incoming or both outgoing. Thus the mark flips precisely at exceptional transitions, so a closed facial walk has an even number of exceptional corner occurrences. A facial walk with no darts has none. Each odd vertex contributes exactly one exceptional occurrence across all facial walks, since each cyclic corner belongs to one face. Pair the assigned odd vertices within each face. The pairs are edges of the cofacial graph and together cover every odd vertex exactly once.

**Sufficiency.** For each matched pair choose a face containing both ends and, if a vertex occurs more than once on its walk, choose one occurrence of that vertex. Each face now has an even number of assigned corners. In their cyclic boundary order, pair the first with the second, the third with the fourth, and so on. Draw these new pairs as disjoint chords inside the face disk, before identifying the boundary occurrences in the map. Drawing the original matching edges as chords need not work: they may cross. The new chords give a spherical 2-cell embedded multigraph, and every odd vertex gains one edge end while no even vertex changes degree. The augmented map is Eulerian, meaning every vertex has even degree.

To see why its faces admit two colors, consider a simple cycle in the geometric dual (including a loop or a two-edge cycle if present). Its curve separates the sphere. The primal edges it crosses form the cut between the vertices on the two sides: each crossed edge is crossed once and the other edges avoid the curve. The cut size is even, by summing the even degrees on one side and subtracting twice the number of edges internal to that side. Hence every dual cycle is even and the dual is bipartite. Orient each edge along the positively traversed boundary of its face of one fixed color. Every edge has exactly one side of that color, and at each corner its two incidences are one incoming and one outgoing: boundaries of the other color are traversed with the opposite sign. Finally delete the new chords. Deleting one end from an alternating cyclic order leaves exactly one like-direction transition at each originally odd vertex, including the single transition at a vertex of degree one. Even vertices are unchanged; the edgeless one-vertex map has the empty orientation and matching.

## Sources

- [The Open Problems Project, problem 32](https://topp.openproblem.net/p32), entry revised September 20, 2004: the question as posed, its settled status, and the spherical criterion.
- Bojan Mohar, [*Bar-Magnet Polyhedra and NS-Orientations of Maps*](https://doi.org/10.1007/s00454-005-1223-x), *Discrete & Computational Geometry* 35 (2006), 481–491, §1, Proposition 2.1, Theorem 2.2, and Corollary 2.3. See [the author's copy, text pp. 1–5 (PDF pp. 2–6)](https://www.sfu.ca/~mohar/Reprints/2006/BM06_DCG35_Mohar_OrientationofMaps.pdf#page=2).
