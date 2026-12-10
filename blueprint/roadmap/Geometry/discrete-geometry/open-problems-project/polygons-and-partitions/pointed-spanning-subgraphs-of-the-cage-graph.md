# Pointed spanning subgraphs of the cage graph

Let $C$ be the cage graph of Aichholzer, Huemer and Krasser, Figure 3: the plane straight-line triangulation with outer triangle $b_1b_2a_1$ and interior vertices $a_2,\ldots,a_6$, obtained from the bird of Figure 2(b) by adding $b_1,b_2$ and the edges shown in Figure 3. The subgraph on $a_1,\ldots,a_6$ is that bird with its given placement, not an arbitrary drawing of its abstract graph. Every connected pointed spanning subgraph of $C$ contains an interior edge incident to $b_1$ or $b_2$. Here an interior edge is any edge other than one of the three sides of $b_1b_2a_1$.

## Depends on

- [Straight-line triangulation of a planar point set](../../../../ComputerScience/computational-geometry/delaunay-triangulations/delaunay-triangulation.md) (only the underlying triangulation, not the Delaunay condition).
- [Pointed plane straight-line graphs](pointed-plane-straight-line-graphs.md).

## Proof depends on

- [Three-ray obstruction to pointedness](three-ray-obstruction-to-pointedness.md).

## Proof

First consider the bird alone (Lemma 2). Its edges are $a_1a_2$, $a_5a_6$, $a_2a_5$, and the edges from each of $a_3,a_4$ to each of $a_2,a_5$. In the drawing, $a_2$ is strictly inside both triangles $a_1a_3a_5$ and $a_1a_3a_4$; $a_5$ is strictly inside both triangles $a_6a_3a_2$ and $a_6a_3a_4$. Connectivity forces the two leaf edges $a_1a_2$ and $a_5a_6$. If a spanning tree also takes $a_2a_5$, either choice of an edge attaching $a_3$ violates pointedness at its other endpoint, by the first triangle at that vertex. Without $a_2a_5$, connectivity requires a two-edge path joining $a_2$ to $a_5$ through one of $a_3,a_4$. Attaching the other of $a_3,a_4$ at either end of that path then violates pointedness by the second triangle at that vertex. Thus the bird has no pointed spanning tree.

Now restrict a connected pointed spanning subgraph of $C$ to the six bird vertices (Lemma 3). Deleting edges preserves pointedness, so if this restriction were connected, a spanning tree of it would be a pointed spanning tree of the bird. A component of the restriction not containing $a_1$ must connect to the rest of the subgraph through $b_1$ or $b_2$. Its edge to one of them is not an outer-triangle edge, since its bird endpoint is not $a_1$.

## Sources

- O. Aichholzer, C. Huemer and H. Krasser, [*Triangulations without pointed spanning trees*](https://doi.org/10.1016/j.comgeo.2007.07.006), [author copy](https://publications.ist.tugraz.at/files/publications/geometry_old/ahk-twpst-07.pdf), §2, Figure 2(b) on p. 3 and Lemmas 2–3 and Figure 3 on p. 4.
