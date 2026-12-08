# Laying out a facet path in strips

Let $K$ be a finite simplicial complex whose underlying space is a connected 2-manifold, possibly with boundary. Give its facets nondegenerate Euclidean triangle metrics agreeing on shared edges. If $K$ has a facet path, it has a vertex-unfolding in which each triangle of the path occupies an otherwise empty vertical strip. In the planar placement the triangles have disjoint interiors, consecutive triangles meet at the shared vertex specified by the path, and the resulting union is connected.

## Depends on

A facet path is a trail in the triangle–vertex incidence graph of $K$ that uses each triangle once, may revisit vertex nodes, and specifies distinct entrance and exit vertices of each triangle. Each triangle has three distinct vertices of $K$. The planar layout keeps each triangle congruent to the original.

## Proof depends on

For a triangle with distinct entrance and exit vertices, choose its planar orientation so that the entrance is leftmost, the exit is rightmost, and the third vertex projects strictly between them horizontally. Place the triangles in path order, placing each entrance at the preceding triangle’s exit. Consecutive strips then share a boundary containing the joining vertex, and the interiors of different triangles lie in disjoint open strips. This is a placement argument and does not require a physical unfolding motion.

## Sources

- Demaine, Eppstein, Erickson, Hart, and O’Rourke, [*Vertex-Unfoldings of Simplicial Manifolds*](https://jeffe.cs.illinois.edu/pubs/pdf/vunfoldx.pdf), SoCG 2002, pp. 237–243, §2, Lemma 2 (simplicial-complex case) and the discussion of strip-boundary contacts following Figure 2.
