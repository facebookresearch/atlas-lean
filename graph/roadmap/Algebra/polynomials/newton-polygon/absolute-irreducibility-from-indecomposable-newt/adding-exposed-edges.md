# How edges are inherited in a polygonal Minkowski sum

Let $P=Q+R$ be a Minkowski sum of convex polygons in the plane. For an edge of $P$, take a nonzero linear functional maximized along that edge. The edge is the sum of the maximizing faces in $Q$ and $R$. Each contributing face is an edge parallel to the resulting edge or a single vertex. Conversely each edge of either polygon contributes to exactly one edge of $P$.

The face selection uses the same outward normal in the two summands. Parallel contributing edges add their lengths; a vertex adds no length.

## Depends on

- [The convex hull of a Minkowski sum is the sum of the convex hulls](../../../../Analysis/convex-analysis-and-variations/convex-hulls-of-finite-sets/convex-hull-of-minkowski-sum.md)
- [Faces of a convex polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces.md)
- [Convex polygons](../../../../Geometry/convex-geometry/combinatorial-convexity/fair-partitions-of-convex-polygons/is-convex-polygon.md)

## Proof depends on

- [Faces of a convex polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces.md)
- [Faces cut out by a functional](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/is-exposed-convex-hull-of-forall-le.md)
- [A face of a polytope is the convex hull of the vertices it contains](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/eq-convex-hull-inter-of-mem-faces.md)
- [The convex hull of a Minkowski sum is the sum of the convex hulls](../../../../Analysis/convex-analysis-and-variations/convex-hulls-of-finite-sets/convex-hull-of-minkowski-sum.md)

## Expansion

The maximum of a linear functional on the sum is the sum of its separate maxima, and equality requires both points to maximize. For a one-dimensional sum face the maximizing faces have at most one dimension and cannot both be points. Use the cyclic order of the outward normals to match each edge of a summand with its unique edge of the sum.

## Sources

- S. Gao and A. G. B. Lauder, [*Decomposition of Polytopes and Polynomials*](https://arxiv.org/pdf/math/0012099v1), arXiv:math/0012099v1 (12 December 2000), §2.3, Lemma 5(a) and its planar formulation in Corollary 6, p. 7. Published in *Discrete & Computational Geometry* 26 (2001), 89–104.
