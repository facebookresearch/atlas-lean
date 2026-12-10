# Is there large face-move distance at prescribed dimension and excess?

Use compact nonempty polytopes defined by finitely many linear half-space inequalities with rational coefficients in some basis of a finite-dimensional real vector space. The dimension is the affine span dimension, and facets are nonempty faces of dimension one less. A face is a convex extreme subset. A simple polytope has exactly its dimension many facets incident to each vertex. The vertices are extreme points. In the $m$-move graph two distinct vertices are adjacent if they belong to a common face of dimension at most $m$. Distances count edges, and the ordinary graph uses $m=1$.

For every real $a,b>0$, are there real $c,\delta>0$ and a natural threshold $N$ with the following property? For every pair of natural numbers $d,e$ with $\min(d,e)\ge N$, there is a simple polytope of dimension $d$ with $d+e$ facets and connected ordinary graph, having vertices at distance at least $ce\min(e^a,d^b)$ in the $\lfloor\min(d,e)^\delta\rfloor$-move graph. The quantifier is over **all** sufficiently large pairs of dimension and excess.

## Depends on

- [Simplex algorithm and the polytope model](../../../convex-geometry/linear-and-integer-optimization/linear-programming/simplex-algorithm.md).
- [Face-move graph](face-move-graph.md).
- Bridge the finite rational half-space and finite convex-hull models; use incidence of faces and distance in the graph with permitted moves.

## Proof depends on

An affirmative answer needs a rational polytope with the exact dimension and facet count for each pair, together with a proof of the distance bound for the allowed face-size floor.

## Expansion

[Facets and vertex graphs of polytope products](facets-and-vertex-graphs-of-polytope-products.md) records the facet-count and adjacency rules for Cartesian products. The facet count and the face-move distance estimate in this question must hold for the same polytope. Preserve all sufficiently large pairs of parameters; a construction imposing an additional bound on $d/e$ would not suffice.

## Remarks

In his Section 1, Santos defines $H(n,d)$ to be the maximum ordinary graph diameter of a $d$-polytope with $n$ facets (Lemma 1.1). He writes: “The best upper bounds we have for $H(n, d)$ in general are a quasi-polynomial one by Kalai and Kleitman [25] and one linear in fixed dimension proved by Barnette and improved by Larman and then Barnette again [1, 3, 35]. These bounds take the following form (the second one assumes $d \ge 3$): $H(n, d) \le n^{\log_2(d)+1}, \quad H(n, d) \le \frac{2^{d-2}}{3} n.$” (§1, display set inline). He states the polynomial Hirsch conjecture as Conjecture 1.3: there is a single polynomial $f(n)$ bounding the diameter of every polytope with $n$ facets.

OpenAI (24 November 2026, §1) writes: ‘There is also a bound with both the dimension $d$ and the facet excess $E = n - d$ prescribed. This includes the classical $d$-step case $E = d$, as well as regimes in which the two parameters grow at very different rates.’ The source is an unrefereed preprint.

## Sources

- F. Santos, “A counterexample to the Hirsch conjecture,” *Annals of Mathematics* (2) 176 (2012), 383–412, Section 1 (Lemma 1.1, the bounds of Kalai–Kleitman and of Barnette and Larman, Conjecture 1.3), <https://doi.org/10.4007/annals.2012.176.1.7>. The locators are those of [author manuscript arXiv:1006.2814v3](https://arxiv.org/abs/1006.2814v3).
- OpenAI, “Superpolynomial graph diameter of simple polytopes,” November 24, 2026, Section 1, Theorem 1.2, [unrefereed preprint](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/paper.pdf).
