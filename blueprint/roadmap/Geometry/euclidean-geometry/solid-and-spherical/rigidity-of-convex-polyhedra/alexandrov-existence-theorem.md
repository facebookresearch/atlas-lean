# Alexandrov's existence theorem

Let $S$ be an abstract two-dimensional polyhedral surface: a space obtained from finitely many convex Euclidean polygons by gluing them isometrically along pairs of edges, with its intrinsic metric (the infimum of lengths of paths). Suppose that $S$ is homeomorphic to the sphere $S^2$ and intrinsically convex: at each of its vertices with curvature $\omega \ne 0$, where $\omega$ is $2\pi$ minus the sum of the polygon angles at that vertex, one has $0 < \omega < 2\pi$. Then $S$ is isometric, as a metric space, either to the boundary $\partial P$ of a convex polytope $P \subset \mathbb{R}^3$ with nonempty interior, with its intrinsic metric, or to a doubly covered convex polygon (two copies of a convex polygon glued along their boundary).

By Alexandrov's uniqueness theorem the polytope $P$ is unique up to an isometry of $\mathbb{R}^3$. Its edges are determined by $S$ but need not be edges of the given polygons.

## Depends on

- [Convex polytope](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/convex-polytope.md): the polytope $P$.

Abstract polyhedral surfaces, their curvature and intrinsic convexity are defined in the statement; the definitions a formal statement needs are listed under Expansion.

## Proof depends on

- [Alexandrov's uniqueness theorem](alexandrov-uniqueness-theorem.md): it makes the realization map from convex polytopes with $n$ vertices to intrinsically convex metrics with $n$ cone points injective.

## Expansion

A sound expansion specifies the following prerequisites and links their statements.

- The definitions of abstract polyhedral surfaces, their cone points and curvatures, and of the spaces of convex polytopes with $n$ labelled vertices and of intrinsically convex metrics on the sphere with $n$ labelled cone points, as manifolds of the same dimension $3n - 6$.
- Continuity and properness of the realization map between these spaces, with the degenerate doubly covered polygons as boundary cases.
- The mapping lemma used to conclude surjectivity: a continuous, injective and proper map between connected manifolds of the same dimension is surjective.

## Sources

- I. Pak, *Lectures on Discrete and Polyhedral Geometry*, <https://www.math.ucla.edu/~pak/geompol8.pdf>, Theorem 37.1 (Alexandrov existence theorem) with the definition of intrinsically convex surfaces in §37.1, proved there from the mapping lemma (Theorem 41.8) and Theorem 27.7.
- Wikipedia, *Alexandrov's theorem on polyhedra*, revision 1380650696 (17 October 2026).
