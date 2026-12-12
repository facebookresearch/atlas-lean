# Euclidean Voronoi diagram of segments in space

Let the *sites* be a finite set of $n$ closed line segments in $\mathbb{R}^3$. The distance from a point $x$ to a site $s$ is the Euclidean distance to the closed segment, $d(x, s) = \min\{\lVert x - y \rVert : y \in s\}$, which differs from the distance to the line through $s$.

The *Voronoi diagram* of the sites partitions $\mathbb{R}^3$ into maximal regions such that all points within one region have the same nearest site. It is a three-dimensional cell complex whose features are vertices, edges, two-dimensional faces and three-dimensional cells, and its *combinatorial complexity* is the total number of its cells of all dimensions.

Distance to a whole line is a different model, with [its own page](voronoi-diagram-of-lines-in-space.md).

## Related topics

- [Voronoi diagram of a planar point set](../../voronoi-diagrams/voronoi-diagram.md): the diagram of point sites in the plane.

## Sources

- G. Barequet, E. Papadopoulou and M. Suderland, "Unbounded Regions of High-Order Voronoi Diagrams of Lines and Segments in Higher Dimensions", *30th International Symposium on Algorithms and Computation* (ISAAC 2019), LIPIcs 149, Article 62, doi:[10.4230/LIPIcs.ISAAC.2019.62](https://doi.org/10.4230/LIPIcs.ISAAC.2019.62), Section 1 (the nearest Voronoi diagram "partitions the underlying space into maximal regions such that all points within one region have the same nearest site"), Section 2.1 (sites that are "n (possibly intersecting) line segments or n lines in Rᵈ", and the distance from a point to a site as the minimum Euclidean distance to the points of the site) and Section 2.4: "Let M be a cell complex in Rᵈ. The complexity of M is the total number of its cells of all dimensions."
- [The Open Problems Project, problem 3](https://topp.openproblem.net/p3), source file `Problems/P.000003` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement (the Voronoi diagram of a set of line segments in three dimensions).
