# Is there large face-move distance at prescribed dimension and facet excess?

Use compact nonempty polytopes defined by finitely many linear half-space inequalities with rational coefficients in some basis of a finite-dimensional real vector space. The dimension is the affine span dimension, and facets are nonempty faces of dimension one less. A face is a convex extreme subset. A simple polytope has exactly its dimension many facets incident to each vertex. The vertices are extreme points. In the $m$-move graph two distinct vertices are adjacent if they belong to a common face of dimension at most $m$. Distances count edges, and the ordinary graph uses $m=1$.

This is the statement that for every real $a,b>0$, there are real $c,\delta>0$ and a natural threshold $N$ such that for all natural $d,e$ with $\min(d,e)\ge N$ there exists a simple polytope of dimension $d$ with $d+e$ facets and connected ordinary graph, having vertices at distance at least $ce\min(e^a,d^b)$ in the $\lfloor\min(d,e)^\delta\rfloor$-move graph. The quantifier is over **all** sufficiently large pairs of dimension and excess.

Santos, who lets "$H(n,d)$ denote the maximum possible diameter of the graph of a $d$-polytope with $n$ facets" (Lemma 1.1), writes that "The best upper bounds we have for $H(n, d)$ in general are a quasi-polynomial one by Kalai and Kleitman [25] and one linear in fixed dimension", $H(n,d)\le n^{\log_2(d)+1}$ and, for $d\ge 3$, $H(n,d)\le \frac{2^{d-2}}{3}n$, that "In particular, no polynomial upper bound is known", and poses "Conjecture 1.3 (Polynomial Hirsch Conjecture). There is a polynomial $f(n)$ such that the diameter of every polytope with $n$ facets is bounded above by $f(n)$" (Section 1). A 2026 preprint claims a proof of the statement: OpenAI, "Superpolynomial graph diameter of simple polytopes", states it as its Theorem 1.2 and writes that "This includes the classical $d$-step case $E = d$" (Section 1).

## Depends on

- [Simplex algorithm and the polytope model](../../../convex-geometry/linear-programming/simplex-algorithm.md)
- Bridge the finite rational half-space and finite convex-hull models; incidence of faces and distance in the graph with permitted moves.

## Proof depends on

A plan for a statement that no refereed source proves.

- Build a rational polytope with the exact dimension and facet count for each pair and verify the distance under the allowed face-size floor.

## Expansion

A plan for a statement that no refereed source proves.

Separate the parameter choices from the geometric construction and confirm no additional bounds on $d/e$ are imposed.

The following is derived here, not stated in the source. The statement would refute the polynomial Hirsch conjecture: for a natural number $k$ take $a=b=k+1$ and $e=d\ge N$; the polytope given for $(d,d)$ has $n=2d$ facets and two vertices at distance at least $c\,d^{k+2}$ in the $\lfloor d^\delta\rfloor$-move graph, which contains the ordinary graph as $\lfloor d^\delta\rfloor\ge1$, so their ordinary distance is at least $c\,d^{k+2}=c\,(n/2)^{k+2}$, which exceeds $C(n+1)^k$ for every constant $C$ once $n$ is large.

## Sources

- F. Santos, "A counterexample to the Hirsch conjecture", *Annals of Mathematics* (2) 176 (2012), 383–412, Section 1 (Lemma 1.1, the bounds of Kalai–Kleitman and of Barnette and Larman, Conjecture 1.3), <https://doi.org/10.4007/annals.2012.176.1.7>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1006.2814v3. Its reference 25 is G. Kalai and D. J. Kleitman, "A quasi-polynomial bound for the diameter of graphs of polyhedra", *Bulletin of the American Mathematical Society* 26 (1992), 315–316.
- F. Santos, "A counterexample to the Hirsch conjecture", arXiv:1006.2814v3 (2011), Section 1 (Lemma 1.1, Conjecture 1.3), <https://doi.org/10.48550/arXiv.1006.2814>.
- OpenAI, "Superpolynomial graph diameter of simple polytopes", preprint, November 24, 2026, Theorem 1.2 (Section 1), <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/paper.pdf>.
