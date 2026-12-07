# Is there large face-move distance at prescribed dimension and excess?

Use compact nonempty polytopes defined by finitely many linear half-space inequalities with rational coefficients in some basis of a finite-dimensional real vector space. The dimension is the affine span dimension, and facets are nonempty faces of dimension one less. A face is a convex extreme subset. A simple polytope has exactly its dimension many facets incident to each vertex. The vertices are extreme points. In the $m$-move graph two distinct vertices are adjacent if they belong to a common face of dimension at most $m$. Distances count edges, and the ordinary graph uses $m=1$.

For every real $a,b>0$, are there real $c,\delta>0$ and a natural threshold $N$ with the following property? For every pair of natural numbers $d,e$ with $\min(d,e)\ge N$, there is a simple polytope of dimension $d$ with $d+e$ facets and connected ordinary graph, having vertices at distance at least $ce\min(e^a,d^b)$ in the $\lfloor\min(d,e)^\delta\rfloor$-move graph. The quantifier is over **all** sufficiently large pairs of dimension and excess.

## Depends on

- [Simplex algorithm and the polytope model](../../../convex-geometry/linear-programming/simplex-algorithm.md).
- [Face-move graph](face-move-graph.md).
- Bridge the finite rational half-space and finite convex-hull models; use incidence of faces and distance in the graph with permitted moves.

## Proof depends on

An affirmative answer needs a rational polytope with the exact dimension and facet count for each pair, together with a proof of the distance bound for the allowed face-size floor.

## Expansion

[Facets and vertex graphs of polytope products](facets-and-vertex-graphs-of-polytope-products.md) records the facet-count and adjacency rules for Cartesian products. The facet count and the face-move distance estimate in this question must hold for the same polytope. Preserve all sufficiently large pairs of parameters; a construction imposing an additional bound on $d/e$ would not suffice.

## Remarks

In his Section 1, Santos defines $H(n,d)$ to be the maximum ordinary graph diameter of a $d$-polytope with $n$ facets (Lemma 1.1). He gives the general bound $H(n,d)\le n^{\log_2(d)+1}$ of Kalai and Kleitman and the bound $H(n,d)\le (2^{d-2}/3)n$ for fixed $d\ge3$. He poses the polynomial Hirsch conjecture (Conjecture 1.3): there is a single polynomial $f(n)$ bounding the diameter of every polytope with $n$ facets.

The unrefereed preprint dated November 24, 2026, states an affirmative answer as Theorem 1.2 and notes that it includes the classical $d$-step case $e=d$. This page presents the question rather than a settled affirmative answer.

The following is a deduction from an affirmative answer, not a claim that the answer is known. For a natural number $k$ take $a=b=k+1$ and $e=d\ge N$. The resulting polytope has $n=2d$ facets and two vertices at distance at least $c d^{k+2}$ in the $\lfloor d^\delta\rfloor$-move graph. Since $\lfloor d^\delta\rfloor\ge 1$, that graph contains the ordinary graph, so their ordinary distance is at least $c(n/2)^{k+2}$. This exceeds $C(n+1)^k$ for each fixed $C>0$ once $n$ is large and would refute the polynomial Hirsch conjecture.

## Sources

- F. Santos, “A counterexample to the Hirsch conjecture,” *Annals of Mathematics* (2) 176 (2012), 383–412, Section 1 (Lemma 1.1, the bounds of Kalai–Kleitman and of Barnette and Larman, Conjecture 1.3), <https://doi.org/10.4007/annals.2012.176.1.7>. The locators are those of [author manuscript arXiv:1006.2814v3](https://arxiv.org/abs/1006.2814v3).
- OpenAI, “Superpolynomial graph diameter of simple polytopes,” November 24, 2026, Section 1, Theorem 1.2, [unrefereed preprint](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/paper.pdf).
