# Euclidean Voronoi diagram of lines in space

Let the *sites* be a finite set of $n$ lines in $\mathbb{R}^3$. The distance from a point $x$ to a site $\ell$ is the Euclidean distance to the whole line, $d(x, \ell) = \min\{\lVert x - y \rVert : y \in \ell\}$.

The *Voronoi diagram* of the sites partitions $\mathbb{R}^3$ into maximal regions such that all points within one region have the same nearest site. It is a three-dimensional cell complex whose features are vertices, edges, two-dimensional faces and three-dimensional cells, and its *combinatorial complexity* is the total number of its cells of all dimensions.

Distance to a closed segment is a different model, with [its own page](voronoi-diagram-of-segments-in-space.md).

## Related topics

- [Voronoi diagram of a planar point set](../../voronoi-diagrams/voronoi-diagram.md): the diagram of point sites in the plane.

## Sources

- E. Papadopoulou and Z. Wang, "The Voronoi Diagram of Four Lines in $\mathbb{R}^3$", *42nd International Symposium on Computational Geometry* (SoCG 2026), LIPIcs 367, Article 84, doi:[10.4230/LIPIcs.SoCG.2026.84](https://doi.org/10.4230/LIPIcs.SoCG.2026.84), Section 2: "The distance d(x, ℓ) from a point x ∈ R³ to a line ℓ ∈ L is defined as d(x, ℓ) = min{d(x, y) | y ∈ ℓ}"; "The nearest Voronoi diagram of L, denoted NVD(L), subdivides R³ into maximal regions, each consisting of points closer to one line than to any other line"; "Each diagram is a 3D cell complex, whose features are vertices, edges, faces (2D), and cells (3D)."
- G. Barequet, E. Papadopoulou and M. Suderland, "Unbounded Regions of High-Order Voronoi Diagrams of Lines and Segments in Higher Dimensions", *30th International Symposium on Algorithms and Computation* (ISAAC 2019), LIPIcs 149, Article 62, doi:[10.4230/LIPIcs.ISAAC.2019.62](https://doi.org/10.4230/LIPIcs.ISAAC.2019.62), Section 1 (the nearest Voronoi diagram "partitions the underlying space into maximal regions such that all points within one region have the same nearest site") and Section 2.4: "Let M be a cell complex in Rᵈ. The complexity of M is the total number of its cells of all dimensions."
- E. Park and K. Han, "Quadratic Complexity of Voronoi Diagrams in $\mathbb{R}^3$ for Lines from One Ruling of a Regulus", arXiv:2608.27114v3, 2026, <https://arxiv.org/abs/2608.27114v3>, Section 1 (the same measure, "the total number of vertices, edges, two-dimensional faces, and connected three-dimensional cells"). The source is an unrefereed preprint.
