# Zipper unfoldings of convex polyhedra

**Open question (TOPP 77).** Does every three-dimensional convex polyhedron admit a zipper unfolding? As posed in TOPP 77, this means cutting its surface along one simple polygonal path that visits every original vertex, then developing the cut surface into one nonoverlapping polygon in the plane. The path may cross facet interiors; it need not follow the original edges.

## Depends on

- [Convex polytope](../../part-01/platonic-solids-and-regular-polytopes/convex-polytope.md)
- [Face of a convex polytope](../../part-01/platonic-solids-and-regular-polytopes/is-face.md): the original vertices are the zero-dimensional faces, and the facets are the two-dimensional faces.

## Related results and questions

If the cut is contained in the original 1-skeleton, successive original vertices along it are adjacent: changing edges would require meeting another vertex. Listing the vertices in order therefore gives a [Hamiltonian path](../../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/has-hamiltonian-path.md). This is necessary for an edge-only zipper, not a guarantee of nonoverlap. [Brown's edge-graph obstruction](convex-polyhedron-without-hamiltonian-path.md) rules out that restriction in general, not the question above.

[TOPP 9](edge-nets-of-convex-polyhedra.md) restricts cuts to edges but does not require their cut pattern to be one path. [TOPP 43](unrestricted-cuts-on-a-closed-polyhedron.md) concerns an unrestricted cut pattern, not the single-path condition of TOPP 77.

## Sources

- [The Open Problems Project, Problem 77: Zipper Unfoldings of Convex Polyhedra](https://topp.openproblem.net/p77), Statement, Status/Conjectures, and Partial and Related Results.
