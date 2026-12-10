# TOPP 42: Vertex-unfolding polyhedra

Given a closed polyhedral surface whose original facets are simply connected and whose every edge is incident to exactly two facets, can cuts along its original edges produce a single connected flat layout of the original facets with pairwise disjoint interiors? All edges may be cut: the retained attachments may consist only of contacts at vertices shared by the original facets. In particular, does every convex polyhedron admit such a layout?

The planar layout need not be a simple polygon: its interior may be disconnected. The question concerns the resulting layout, not a continuous physical motion from the surface to that layout.

## Depends on

The original facets, edges and vertices of the polyhedral surface and their incidences.

- [Convex polytope](../../part-01/platonic-solids-and-regular-polytopes/convex-polytope.md) (convex subquestion only).
- [Face of a convex polytope](../../part-01/platonic-solids-and-regular-polytopes/is-face.md) (for the facets in the convex subquestion only).

## Proof depends on

This page poses the question; it asserts no answer.

## Related result

[Vertex-unfolding a connected triangulated surface](triangulated-surface-vertex-unfolding.md) applies when the original facets, together with their edges and vertices, already form a finite simplicial complex whose underlying space is a connected 2-manifold. The theorem also allows boundary in that setting. Having triangular faces alone does not supply these hypotheses. Subdividing a polygonal facet would introduce new edges along which that theorem could cut. Those diagonals are not original facet edges, so this does not settle the question for arbitrary polygonal facets, including the convex subquestion.

## Sources

- [The Open Problems Project, Problem 42](https://topp.openproblem.net/p42), Statement and Partial and Related Results.
- Demaine, Eppstein, Erickson, Hart, and O’Rourke, [*Vertex-Unfoldings of Simplicial Manifolds*](https://jeffe.cs.illinois.edu/pubs/pdf/vunfoldx.pdf), SoCG 2002, pp. 237–243, §§1 and 5(1) (layout convention and the distinction between triangular and polygonal facets).
