# Ordinary polytope graph diameters grow superpolynomially

Use nonempty compact polytopes defined by finitely many linear half-space inequalities with rational coefficients and right-hand sides in a basis of a finite-dimensional real vector space. The dimension is the dimension of the affine span. A face is a convex extreme subset, a vertex is an extreme point, and a facet is a nonempty face of dimension one less than that of the polytope. A polytope is simple if each vertex belongs to exactly as many facets as the polytope's dimension. The ordinary vertex graph $G(P)$ joins two vertices when they share an edge. Its diameter is the maximum, over pairs of vertices, of the number of edges in a shortest walk between them.

There is a family $(P_n)_{n\in\mathbb N}$ of such polytopes. For all sufficiently large $n$, the polytope $P_n$ is simple, has a connected ordinary vertex graph, and has exactly $n$ facets. For each real $\varepsilon>0$, its dimension is eventually at most $n^\varepsilon$. For each real $q$, its ordinary graph diameter is eventually at least $n^q$.

The fixed-polynomial formulation asserts that there is a family $(Q_n)_{n\in\mathbb N}$ of such polytopes. For all sufficiently large $n$, the polytope $Q_n$ is simple, has a connected ordinary vertex graph, and has exactly $n$ facets. For each real $\varepsilon>0$, its dimension is eventually at most $n^\varepsilon$. For every fixed real polynomial $p$, eventually $p(n)<\operatorname{diam}(G(Q_n))$. The threshold can depend on $p$; the family cannot. Both formulations concern the ordinary graph, not a graph that permits moves across larger faces.

## Depends on

- [The half-space model of a polytope](../../../convex-geometry/linear-programming/simplex-algorithm.md).
- [Faces of a convex polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces.md), [dimension](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/dim.md), and [face numbers](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/face-number.md). Relate the finite rational half-space model here to the finite convex-hull model of the linked pages.
- [The graph of a polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/graph.md) and [its combinatorial diameter](combinatorial-diameter-of-a-polytope.md).
- [Polynomials in one variable](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md).

## Proof depends on

- The [low-dimensional face-move construction](superpolynomial-distance-with-face-moves.md) with the constant allowance $1$. The cited solution proves the fixed-polynomial formulation using the power-bound theorem.

## Remarks

In Section 1 of the 2012 paper, Santos lets “$H(n,d)$ denote the maximum possible diameter of the graph of a $d$-polytope with $n$ facets” (Lemma 1.1). The paper says that “The best upper bounds we have for $H(n, d)$ in general are a quasi-polynomial one by Kalai and Kleitman [25] and one linear in fixed dimension”, with $H(n,d)\le n^{\log_2(d)+1}$ and, for $d\ge3$, $H(n,d)\le \frac{2^{d-2}}{3}n$. The latter bound is due to Barnette and Larman. The statement that “In particular, no polynomial upper bound is known” is historical. [Conjecture 1.3](polynomial-hirsch-conjecture.md) asks for a single polynomial bound in the facet count, independent of dimension.

The source's claims beyond the statement above. The OpenAI manuscript says in its abstract: “For every sufficiently large $n$, we construct a bounded simple rational polytope with exactly $n$ facets whose graph diameter grows faster than every fixed power of $n$. Its dimension grows more slowly than every positive power of $n$”. In Section 1 it says of Theorem 1.1: “Taking $s(n) = 1$ disproves the polynomial Hirsch conjecture”. The source is an unrefereed preprint.

For a comparison of the two asymptotic conditions without any polytope construction, see [Growth reformulation for a fixed sequence](README.md#growth-reformulation-for-a-fixed-sequence).

## Sources

- F. Santos, “A counterexample to the Hirsch conjecture,” *Annals of Mathematics* (2) 176 (2012), 383–412, <https://doi.org/10.4007/annals.2012.176.1.7>. The quotes and locators are from [arXiv:1006.2814v3](https://arxiv.org/abs/1006.2814v3), Section 1, Lemma 1.1 and Conjecture 1.3.
- G. Kalai and D. J. Kleitman, “A quasi-polynomial bound for the diameter of graphs of polyhedra,” *Bulletin of the American Mathematical Society* 26 (1992), 315–316, cited as reference 25 by Santos.
- For background on Cartesian products: I. Gleason and I. Hubard, “Products of abstract polytopes,” *Journal of Combinatorial Theory, Series A* 157 (2018), 287–320, <https://doi.org/10.1016/j.jcta.2018.02.002>; [arXiv:1603.03585v1](https://arxiv.org/abs/1603.03585v1), abstract. See also [facets and vertex graphs of polytope products](facets-and-vertex-graphs-of-polytope-products.md).

- OpenAI, *Superpolynomial graph diameter of simple polytopes*, Theorem 1.1, [manuscript dated November 24, 2026](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/paper.pdf). The manuscript is an unrefereed preprint.
- The fixed public Lean solution at the same revision: [`OAI.Geometry.Hirsch.superpolynomial_graph_diameter`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Main.lean#L65-L77) for the power bound and [`OAI.Geometry.Hirsch.graph_diameter_beats_polynomials`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Main.lean#L79-L102) for the fixed-polynomial bound. See the [Comparator configuration naming both statements](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Hirsch.json) and the [formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/380.md).
