# Pointed plane straight-line graphs

In a fixed plane straight-line drawing of a finite graph, a vertex is *pointed* if all the rays from it along its incident edges fit in a sector of angle strictly less than $\pi$. Equivalently, if the vertex has incident edges, there is a gap strictly greater than $\pi$ between successive incident rays in cyclic order (the single ray at a leaf leaves a full turn). An isolated vertex is pointed by the ray condition.

The drawing is *pointed* if every vertex is pointed. A spanning tree chosen as a subgraph of a plane straight-line graph is pointed when the drawing of the tree with the inherited vertex positions is pointed. At each vertex, only the edges chosen for the tree are tested, not all edges of the ambient graph.

## Depends on

- [Spanning tree within an edge set](../../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/is-spanning-tree-in.md) (the underlying tree condition).

## Proof depends on

No additional prerequisites.

## Sources

- O. Aichholzer, C. Huemer and H. Krasser, [*Triangulations without pointed spanning trees*](https://doi.org/10.1016/j.comgeo.2007.07.006), [author copy](https://publications.ist.tugraz.at/files/publications/geometry_old/ahk-twpst-07.pdf), §1, p. 2.
