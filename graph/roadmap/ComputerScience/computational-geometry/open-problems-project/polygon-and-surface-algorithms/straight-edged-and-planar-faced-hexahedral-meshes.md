# Straight-edged and planar-faced hexahedral meshes

Let $P$ be a polyhedron in $\mathbb{R}^3$ homeomorphic to a closed ball whose boundary is meshed by planar quadrilaterals, and let
$H$ be a [topological hexahedral mesh](topological-hexahedral-mesh-extending-a-boundary-quadrilateral-mesh.md) of $P$
extending that boundary mesh. Then:

- $H$ is *straight-edged* if every edge of $H$ is a straight line segment; its faces need not be planar;
- $H$ is *planar-faced* if every face of every cell of $H$ is a planar quadrilateral, so that every cell is a polyhedron
  with six quadrilateral faces combinatorially equivalent to a cube.

A *geometric* hexahedral mesh in Eppstein's sense asks more: its cells are convex polyhedra combinatorially equivalent to
cubes.

## Depends on

- [Topological hexahedral mesh extending a boundary quadrilateral mesh](topological-hexahedral-mesh-extending-a-boundary-quadrilateral-mesh.md)

## Sources

- [The Open Problems Project, problem 27](https://topp.openproblem.net/p27), source file `Problems/P.000027` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Partial and Related Results (a "geometric" hexahedral mesh "with all cells having planar faces"; hexahedra with
  "straight segment edges", whose "faces are not necessarily planar").
- D. Eppstein, "Linear complexity hexahedral mesh generation", *Comput. Geom.* 12 (1999), 3–16, <https://doi.org/10.1016/S0925-7721(98)00032-7>, read in the preprint arXiv:cs/9809109v1 <https://arxiv.org/abs/cs/9809109v1>: Sec. 5, p. 9 ("geometric mesh generation (partition into convex polyhedra combinatorially equivalent to cubes)").
