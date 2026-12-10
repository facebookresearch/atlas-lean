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

Use the wing drawing in Figure 4, with its two outer tips on opposite sides of $ab$, and join three copies at $a'$ as in Figure 5. Let $T$ be a pointed spanning tree of a straight-line triangulation completing this drawing on its vertex set. A new edge cannot cross a drawn boundary or run through an existing vertex. In a region already triangulated, an edge entering a triangular face cannot leave it without meeting its boundary; an edge between corners of that face is already present. In particular, completion neither adds an edge inside a cage nor lets a vertex strictly inside a cage attach to a vertex outside it.

**Cage interface.** In each cage, restrict $T$ to the six bird vertices, including the boundary corner $a_1$ of Figure 3. This is a subgraph of the original bird drawing. It is disconnected: if connected, it would have a spanning tree, still pointed because deleting edges only removes incident rays, contrary to Lemma 2. Choose a component not containing $a_1$. All of its vertices are strictly inside the cage triangle. Since $T$ is connected, a tree edge leaves this component. It cannot end at another bird vertex, which would put that vertex in the same component, or at a vertex outside the cage triangle, which would cross its boundary. Thus it attaches to $b_1$ or $b_2$ along an interior cage edge. This is the interface form of the argument for Lemma 3; it does not require the restriction of $T$ to the whole cage to be connected.

**Forcing in one wing.** In Figure 5 the three regions at $a'$ are the sectors between the two outer rays of each wing, toward its two tips. Any choice of one ray in each of these three sectors has all cyclic gaps strictly less than $\pi$, so the rays cannot fit into a sector of angle less than $\pi$. Thus one wing $W$ has no tree edge from $a'$ to its vertices. The interface argument then forces an interior edge of the $a'b$ cage at $b$. At $b$, Figure 4 places the rays into the $a'b$ cage and the rays toward the two tip regions in three sectors with the same strict gap property. Each tip sector contains the rays into its $bc$ cage and the rays from $b$ to the four added points on that side. One tip sector at $b$ therefore has no tree edge. Call its $bc$ cage $B$ and its corner $c$, as in Figure 5. The interfaces of $B$ and of the $a'c$ cage force interior edges at $c$ in both. In Figure 4 these two groups of cage rays at $c$, together with the rays to its added points, again occupy three sectors with the strict gap property. The forced rays in the two cages exclude every edge from $c$ to those points.

**The final star.** Let $d$ be the outer tip on this side of $W$. In Figure 4 the other three added points lie strictly inside the already triangulated region bounded by $a'c$, $cb$, $bd$ and $da'$ (with $a'$ denoted by $a$ there). Completion cannot give those three any new edges or a connection through that boundary. Their drawn edges to $a'$, $b$ or $c$ have just been excluded. Among the four added points the only edges are the three bold edges drawn in Figure 4. The two interior leaves must each attach to the center, and their three-vertex set can reach the rest of $T$ only via the center-to-tip edge. This remains necessary even if the tip itself gets new exterior edges. All three rays are therefore present at the center, which lies strictly inside the triangle of the three leaves. The three-ray obstruction contradicts pointedness there. The authors describe a construction on 124 points.

## Sources

- O. Aichholzer, C. Huemer and H. Krasser, [*Triangulations without pointed spanning trees*](https://doi.org/10.1016/j.comgeo.2007.07.006), [author copy](https://publications.ist.tugraz.at/files/publications/geometry_old/ahk-twpst-07.pdf): §1, pp. 2–3 for the conjecture and point count; §2, pp. 3–4 for Lemmas 2–3 and pp. 5–6 for Theorem 4.
