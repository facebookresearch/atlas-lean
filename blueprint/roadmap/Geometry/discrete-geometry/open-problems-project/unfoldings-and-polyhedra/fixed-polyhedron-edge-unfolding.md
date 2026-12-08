# Edge nets of a fixed convex polyhedron

**Question as posed (TOPP 9).** Given a fixed full-dimensional compact convex polyhedron in Euclidean three-space, can its boundary be cut only along its original edges so that the cut surface has an injective planar development that preserves the lengths of paths in the cut surface and whose image is one connected, simple, nonoverlapping polygon?

The cuts must not pass through face interiors. The question asks for a planar development of the given geometry, not a continuous motion from the polyhedron to the plane. TOPP 43 asks about general cuts on closed polyhedra, and TOPP 77 asks for a single cut path through all vertices; neither is the edge-only question here.

## Depends on

- [Convex polytope](../../part-01/platonic-solids-and-regular-polytopes/convex-polytope.md): the three-dimensional solid whose boundary is cut.
- [Face of a convex polytope](../../part-01/platonic-solids-and-regular-polytopes/is-face.md): the original edges are the one-dimensional faces.

Length preservation is intrinsic: distances are infima of path lengths within the cut surface and, after development, within its polygonal image. The map must be injective even on the boundary, but need not preserve ambient point-to-point Euclidean distances or make the polygon convex. See Ghomi, §4, pp. 3064–3065, for the cut surface and its locally isometric development.

## Proof depends on

The question does not assume an answer.

## Related result

[Simple edge unfolding after affine stretching](simple-edge-unfolding-after-affine-stretching.md) gives an edge unfolding for a stretched affine image. It preserves the combinatorial type, but the affine stretch changes the metric, so the result does not supply a development of the given polyhedron.

## Sources

- [The Open Problems Project, problem 9](https://topp.openproblem.net/p9), Statement.
- Mohammad Ghomi, [*Affine unfoldings of convex polyhedra*](https://msp.org/gt/2014/18-5/gt-v18-n5-p09-p.pdf), *Geometry & Topology* **18** (2014), 3055–3090, §1, pp. 3055–3056 and Note 1.5, p. 3058.
