# Is there no uniform polynomial Hirsch bound for simple rational polytopes?

Use compact nonempty polytopes defined by finitely many linear half-space inequalities with rational coefficients in some basis of a finite-dimensional real vector space. The dimension is the affine span dimension, and facets are nonempty faces of dimension one less. A face is a convex extreme subset. A simple polytope has exactly its dimension many facets incident to each vertex. The vertices are extreme points. In the $m$-move graph two distinct vertices are adjacent if they belong to a common face of dimension at most $m$. Distances count edges, and the ordinary graph uses $m=1$.

This is the statement that there are no natural constants $C,e$ such that, for every simple rational polytope with connected ordinary graph, every vertex-pair distance is at most $C(f+1)^e$, where $f$ is its number of facets. This is the negation of a uniform bound on all such polytopes, not a claim about one fixed dimension.

Santos, who lets "$H(n,d)$ denote the maximum possible diameter of the graph of a $d$-polytope with $n$ facets" (Lemma 1.1), writes that "The best upper bounds we have for $H(n, d)$ in general are a quasi-polynomial one by Kalai and Kleitman [25] and one linear in fixed dimension", $H(n,d)\le n^{\log_2(d)+1}$ and, for $d\ge 3$, $H(n,d)\le \frac{2^{d-2}}{3}n$, that "In particular, no polynomial upper bound is known", and poses "Conjecture 1.3 (Polynomial Hirsch Conjecture). There is a polynomial $f(n)$ such that the diameter of every polytope with $n$ facets is bounded above by $f(n)$" (Section 1). A 2026 preprint claims a proof of the statement: OpenAI, "Superpolynomial graph diameter of simple polytopes", opens its abstract with "We disprove the polynomial Hirsch conjecture", and writes of its Theorem 1.1 that "Taking $s(n) = 1$ disproves the polynomial Hirsch conjecture" (Section 1).

## Depends on

- [Simplex algorithm and the polytope model](../../../convex-geometry/linear-programming/simplex-algorithm.md)
- Bridge the finite rational half-space and finite convex-hull models; incidence of faces and distance in the graph with permitted moves.

## Proof depends on

A plan for a statement that no refereed source proves.

- [Eventual superpolynomial graph diameters](ordinary-graph-diameter-beats-all-polynomials.md)
- Use a family whose ordinary diameters eventually exceed the candidate polynomial.

## Expansion

A plan for a statement that no refereed source proves.

Show that on the connected finite vertex graph the diameter is attained by a pair, then use the prescribed candidate polynomial with $f=n$.

## Sources

- F. Santos, "A counterexample to the Hirsch conjecture", *Annals of Mathematics* (2) 176 (2012), 383–412, Section 1 (Lemma 1.1, the bounds of Kalai–Kleitman and of Barnette and Larman, Conjecture 1.3), <https://doi.org/10.4007/annals.2012.176.1.7>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1006.2814v3. Its reference 25 is G. Kalai and D. J. Kleitman, "A quasi-polynomial bound for the diameter of graphs of polyhedra", *Bulletin of the American Mathematical Society* 26 (1992), 315–316.
- F. Santos, "A counterexample to the Hirsch conjecture", arXiv:1006.2814v3 (2011), Section 1 (Lemma 1.1, Conjecture 1.3), <https://doi.org/10.48550/arXiv.1006.2814>.
- OpenAI, "Superpolynomial graph diameter of simple polytopes", preprint, November 24, 2026, abstract and Theorem 1.1 (Section 1), <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/paper.pdf>.
