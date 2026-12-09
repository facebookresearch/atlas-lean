# Do vertex distances in simple rational polytopes exceed every bound $C(f+1)^k$?

Use nonempty compact polytopes defined by finitely many linear inequalities with rational coefficients and right-hand sides in a basis of a finite-dimensional real vector space. A face is a convex extreme subset, a vertex is an extreme point, and a facet is a nonempty face of dimension one less than that of the polytope. A polytope is simple if each vertex belongs to as many facets as the polytope's dimension. Write $f(P)$ for its number of facets and $d_1(u,v)$ for the shortest walk length, measured in edges, between vertices in the ordinary vertex–edge graph.

This is the statement that there are no natural numbers $C$ and $k$ such that every simple rational polytope $P$ with connected ordinary graph and every pair of vertices $u,v$ of $P$ satisfy

$$
d_1(u,v)\le C\bigl(f(P)+1\bigr)^k.
$$

The bound being ruled out is uniform in the dimension. The statement uses the simple rational subclass and the shifted power bound of the formal source.

Status (9 December 2026): the sources cited for this statement are OpenAI's public Lean development at a fixed revision and an unrefereed 2026 preprint by OpenAI (Sources); no refereed source cited here proves it.

## Depends on

- [The half-space model of a polytope](../../../convex-geometry/linear-programming/simplex-algorithm.md).
- [Faces of a convex polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces.md), [dimension](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/dim.md), and [face numbers](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/face-number.md).
- [The graph of a polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/graph.md) and [the ordinary case of the face-move graph](face-move-graph.md).

## Proof depends on

- The distance lower bound from the [low-dimensional face-move construction](superpolynomial-distance-with-face-moves.md) with allowance $1$.

## Sources

- OpenAI, [`OAI.Geometry.Hirsch.not_polynomialHirsch`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Main.lean#L104-L108) and [the implication from the construction](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Statements.lean#L61-L81) at the fixed public Lean revision. The [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Hirsch.json) names the no-bound statement.
- OpenAI, *Superpolynomial graph diameter of simple polytopes*, preprint, November 24, 2026, Theorem 1.1 with $s(n) = 1$, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/paper.pdf). The source is a preprint; no published version is listed.
- For the original [polynomial Hirsch conjecture](polynomial-hirsch-conjecture.md), F. Santos, “A counterexample to the Hirsch conjecture,” *Annals of Mathematics* (2) 176 (2012), 383–412, <https://doi.org/10.4007/annals.2012.176.1.7>. Conjecture 1.3 is numbered as in [arXiv:1006.2814v3](https://arxiv.org/abs/1006.2814v3).
