# Alexandrov's uniqueness theorem

For a convex polytope $P \subset \mathbb{R}^3$ with nonempty interior, let $S = \partial P$ be its boundary surface and let $d_S(x, y)$, for $x, y \in S$, be the infimum of the lengths of the paths in $S$ from $x$ to $y$: the intrinsic metric of $S$. Let $P, P' \subset \mathbb{R}^3$ be convex polytopes with nonempty interior whose boundaries $S$ and $S'$ are intrinsically isometric: there is a map $\varphi : S \to S'$ with $d_{S'}(\varphi(x), \varphi(y)) = d_S(x, y)$ for all $x, y \in S$. Then $S$ and $S'$ are congruent: there is an isometry $g$ of $\mathbb{R}^3$ with $g(S) = S'$.

The proof applies the subdivided-surface form of Cauchy's rigidity theorem to the common refinement of the face structures of $S$ and $S'$ transported by $\varphi$. No combinatorial equivalence is assumed: the edges of $P'$ need not correspond to edges of $P$, since the intrinsic metric does not see them. The theorem extends Cauchy's rigidity theorem.

## Depends on

- [Convex polytope](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/convex-polytope.md): the polytopes $P$ and $P'$.

Their boundary surfaces and the intrinsic metric are defined in the statement.

## Proof depends on

- [Cauchy's rigidity theorem](cauchy-rigidity-theorem.md): in the form for convex polyhedral surfaces subdivided into convex polygons (see Expansion).

## Expansion

A sound expansion specifies the following prerequisites and links their statements.

- Points of $S$ interior to faces, and interior points of edges, are flat (total face angle $2\pi$), and an intrinsic isometry carries flat points to flat points and shortest paths to shortest paths, so the images of the faces of $P$ are convex polygons in $S'$ containing no vertex of $P'$ in their relative interiors.
- The Cauchy–Alexandrov theorem for convex polyhedral surfaces: two convex polyhedral surfaces subdivided into convex polygons in a combinatorially equivalent way, with corresponding polygons congruent, are congruent.

## Sources

- I. Pak, *Lectures on Discrete and Polyhedral Geometry*, <https://www.math.ucla.edu/~pak/geompol8.pdf>, Theorem 27.7 (Alexandrov uniqueness theorem), with the definition of intrinsic isometry in §27.5 and the reduction to Theorem 27.6 in its proof.
- Wikipedia, *Alexandrov's theorem on polyhedra*, revision 1380650696 (17 October 2026).
