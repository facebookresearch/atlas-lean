# Topological hexahedral mesh extending a boundary quadrilateral mesh

Let $D \subset \mathbb{R}^3$ be a compact connected domain whose boundary is a compact surface, for example a polyhedron. It
need not be [homeomorphic](../../../../Topology/topological-spaces/homeomorphism.md) to a closed ball, and its boundary can
have several components, as for the region between two nested cubes. A *finite cell
complex* is a finite collection of *cells*, sets homeomorphic to closed balls of various dimensions, with pairwise disjoint
relative interiors, such that the boundary of each cell is covered by cells of lower dimension and every nonempty
intersection of two cells is itself a cell. Suppose the boundary of $D$ is covered by a finite cell complex $B$ that is a
*quadrilateral mesh*: every edge (one-dimensional cell) has two vertices (zero-dimensional cells) as its endpoints, and every
face (two-dimensional cell) is bounded by a cycle of four distinct edges.

A *topological hexahedral mesh* of $D$ extending $B$ is a finite cell complex covering $D$ that contains $B$, so that the
boundary mesh is not subdivided, in which every edge and face satisfies the same conditions and every three-dimensional
cell is a *topological hexahedron*: it has six quadrilateral faces on its boundary, meeting in edges and vertices with the
same combinatorial structure as the faces, edges and vertices of a cube. The cells need be neither convex nor polyhedral.

## Depends on

- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md)

## Sources

- D. Eppstein, "Linear complexity hexahedral mesh generation", *Comput. Geom.* 12 (1999), 3–16, <https://doi.org/10.1016/S0925-7721(98)00032-7>, read in the preprint arXiv:cs/9809109v1 <https://arxiv.org/abs/cs/9809109v1>: Sec. 1, p. 1 (the boundary quadrilateral mesh is not subdivided), and Sec. 2, pp. 3–4 (cell complexes, the
  boundary quadrilateralization, hexahedral meshes, and cells that need be neither convex nor polyhedral).
