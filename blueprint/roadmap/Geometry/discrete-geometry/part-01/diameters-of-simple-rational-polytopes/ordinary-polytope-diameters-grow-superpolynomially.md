# Do the ordinary diameters of simple rational polytopes exceed every polynomial?

Use nonempty compact polytopes defined by finitely many linear half-space inequalities with rational coefficients and right-hand sides in a basis of a finite-dimensional real vector space. The dimension is the dimension of the affine span. A face is a convex extreme subset, a vertex is an extreme point, and a facet is a nonempty face of dimension one less than that of the polytope. A polytope is simple if each vertex belongs to exactly as many facets as the polytope's dimension. The ordinary vertex graph $G(P)$ joins two vertices when they share an edge. Its diameter is the maximum, over pairs of vertices, of the number of edges in a shortest walk between them.

The power-bound formulation is the statement that there is a family $(P_n)_{n\in\mathbb N}$ of such polytopes with the following properties. For all sufficiently large $n$, the polytope $P_n$ is simple, has a connected ordinary vertex graph, and has exactly $n$ facets. For each real $\varepsilon>0$, its dimension is eventually at most $n^\varepsilon$. For each real $q$, its ordinary graph diameter is eventually at least $n^q$.

The fixed-polynomial formulation asserts that there is a family $(Q_n)_{n\in\mathbb N}$ of such polytopes. For all sufficiently large $n$, the polytope $Q_n$ is simple, has a connected ordinary vertex graph, and has exactly $n$ facets. For each real $\varepsilon>0$, its dimension is eventually at most $n^\varepsilon$. For every fixed real polynomial $p$, eventually $p(n)<\operatorname{diam}(G(Q_n))$. The threshold can depend on $p$; the family cannot. Both formulations concern the ordinary graph, not a graph that permits moves across larger faces.

Status (9 December 2026): an unrefereed 2026 preprint by OpenAI claims a construction of such a family (see Remarks); no refereed source cited here proves either formulation.

## Depends on

- [The half-space model of a polytope](../../../convex-geometry/linear-programming/simplex-algorithm.md).
- [Faces of a convex polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces.md), [dimension](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/dim.md), and [face numbers](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/face-number.md).
- [The graph of a polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/graph.md) and [its combinatorial diameter](combinatorial-diameter-of-a-polytope.md).
- [Polynomials in one variable](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md).

## Proof depends on

- The [low-dimensional face-move construction](superpolynomial-distance-with-face-moves.md) with the constant allowance $1$.

## Remarks

The source's claims beyond the statement above. Santos (2012, Section 1, Lemma 1.1) lets “$H(n,d)$ denote the maximum possible diameter of the graph of a $d$-polytope with $n$ facets”, writes (Section 1) “The best upper bounds we have for $H(n, d)$ in general are a quasi-polynomial one by Kalai and Kleitman [25] and one linear in fixed dimension proved by Barnette and improved by Larman and then Barnette again [1, 3, 35]. These bounds take the following form (the second one assumes $d \ge 3$): $H(n, d) \le n^{\log_2(d)+1}, \quad H(n, d) \le \frac{2^{d-2}}{3} n.$” (display set inline) and “In particular, no polynomial upper bound is known”, and poses “Conjecture 1.3 (Polynomial Hirsch Conjecture). There is a polynomial $f(n)$ such that the diameter of every polytope with $n$ facets is bounded above by $f(n)$” (Section 1). The OpenAI preprint (November 24, 2026) says in its abstract: “For every sufficiently large $n$, we construct a bounded simple rational polytope with exactly $n$ facets whose graph diameter grows faster than every fixed power of $n$. Its dimension grows more slowly than every positive power of $n$”. In Section 1 it says of Theorem 1.1: “Taking $s(n) = 1$ disproves the polynomial Hirsch conjecture”. The source is a preprint; no published version is listed.

## Sources

- F. Santos, “A counterexample to the Hirsch conjecture,” *Annals of Mathematics* (2) 176 (2012), 383–412, <https://doi.org/10.4007/annals.2012.176.1.7>. The quotes and locators are from [arXiv:1006.2814v3](https://arxiv.org/abs/1006.2814v3), Section 1, Lemma 1.1 and Conjecture 1.3.
- G. Kalai and D. J. Kleitman, “A quasi-polynomial bound for the diameter of graphs of polyhedra,” *Bulletin of the American Mathematical Society* 26 (1992), 315–316, cited as reference 25 by Santos.
- For background on Cartesian products: I. Gleason and I. Hubard, “Products of abstract polytopes,” *Journal of Combinatorial Theory, Series A* 157 (2018), 287–320, <https://doi.org/10.1016/j.jcta.2018.02.002>; [arXiv:1603.03585v1](https://arxiv.org/abs/1603.03585v1), abstract. See also [facets and vertex graphs of polytope products](facets-and-vertex-graphs-of-polytope-products.md).

- OpenAI, *Superpolynomial graph diameter of simple polytopes*, preprint, November 24, 2026, Theorem 1.1, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/paper.pdf). The source is a preprint; no published version is listed.
- The public Lean development at the same fixed revision: [`OAI.Geometry.Hirsch.superpolynomial_graph_diameter`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Main.lean#L65-L77) for the power bound and [`OAI.Geometry.Hirsch.graph_diameter_beats_polynomials`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Main.lean#L79-L102) for the fixed-polynomial bound. See the [Comparator configuration naming both statements](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Hirsch.json) and the [formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/380.md).
