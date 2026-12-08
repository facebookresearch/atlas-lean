# Vertex-unfolding a connected triangulated surface

Let $K$ be a finite simplicial complex whose underlying space is a connected 2-manifold, possibly with boundary. Give its facets nondegenerate Euclidean triangle metrics agreeing on shared edges. Then $K$ has a vertex-unfolding: the triangles can be placed isometrically in the plane with pairwise disjoint interiors, and retained contacts at shared vertices make the layout connected. Joins along edges are not required. The union need not be a simple polygon and its interior may be disconnected.

## Depends on

The triangles, edges and vertices of the simplicial complex, with disk neighborhoods at interior points of the surface and half-disk neighborhoods at boundary points. A vertex-unfolding uses cuts only along edges of the given triangulation and retains sufficient original vertex incidences to make the planar layout connected.

## Proof depends on

- [Facet paths in connected triangulated surfaces](facet-paths-in-triangulated-surfaces.md) gives a facet path that visits every triangle exactly once.
- [Laying out a facet path in strips](facet-path-strip-layout.md) turns that path into a connected planar layout with disjoint triangle interiors.

## Sources

- Erik D. Demaine, David Eppstein, Jeff Erickson, George W. Hart, and Joseph O’Rourke, [*Vertex-Unfoldings of Simplicial Manifolds*](https://jeffe.cs.illinois.edu/pubs/pdf/vunfoldx.pdf), SoCG 2002, pp. 237–243, [DOI: 10.1145/513400.513429](https://doi.org/10.1145/513400.513429), §1, Theorem 1 (existence in the simplicial-complex case); §2, Lemma 2 and §3.2, Theorem 5 (proof).
