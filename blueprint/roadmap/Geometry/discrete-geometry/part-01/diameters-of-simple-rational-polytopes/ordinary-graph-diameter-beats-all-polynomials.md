# Do the ordinary diameters of simple rational polytopes exceed every polynomial?

Use compact nonempty polytopes defined by finitely many linear half-space inequalities with rational coefficients in some basis of a finite-dimensional real vector space. The dimension is the affine span dimension, and facets are nonempty faces of dimension one less. A face is a convex extreme subset. A simple polytope has exactly its dimension many facets incident to each vertex. The vertices are extreme points. In the $m$-move graph two distinct vertices are adjacent if they belong to a common face of dimension at most $m$. Distances count edges, and the ordinary graph uses $m=1$.

This is the statement that there is a family $P_n$ such that eventually it is simple, its ordinary graph is connected and it has exactly $n$ facets. For every $\varepsilon>0$, its dimension is eventually at most $n^\varepsilon$. For every real $q$ its ordinary graph diameter is eventually at least $n^q$, equivalently for every real polynomial $p$ the diameter is eventually strictly larger than $p(n)$. Both bounds use the same single family within each quantified statement.

Santos, who lets "$H(n,d)$ denote the maximum possible diameter of the graph of a $d$-polytope with $n$ facets" (Lemma 1.1), writes that "The best upper bounds we have for $H(n, d)$ in general are a quasi-polynomial one by Kalai and Kleitman [25] and one linear in fixed dimension", $H(n,d)\le n^{\log_2(d)+1}$ and, for $d\ge 3$, $H(n,d)\le \frac{2^{d-2}}{3}n$, that "In particular, no polynomial upper bound is known", and poses "Conjecture 1.3 (Polynomial Hirsch Conjecture). There is a polynomial $f(n)$ such that the diameter of every polytope with $n$ facets is bounded above by $f(n)$" (Section 1). A 2026 preprint claims a proof of the statement: OpenAI, "Superpolynomial graph diameter of simple polytopes", states in its abstract "For every sufficiently large $n$, we construct a bounded simple rational polytope with exactly $n$ facets whose graph diameter grows faster than every fixed power of $n$. Its dimension grows more slowly than every positive power of $n$", and writes of its Theorem 1.1 that "Taking $s(n) = 1$ disproves the polynomial Hirsch conjecture" (Section 1).

## Depends on

- [Simplex algorithm and the polytope model](../../../convex-geometry/linear-programming/simplex-algorithm.md)
- Bridge the finite rational half-space and finite convex-hull models; incidence of faces and distance in the graph with permitted moves.

## Proof depends on

A plan for a statement that no refereed source proves.

- [Face-move distance family](superpolynomial-distance-with-face-moves.md)
- Pass from face moves to ordinary graph distance with the constant choice $m(n)=1$, and compare positive real powers and polynomials.

## Expansion

A plan for a statement that no refereed source proves.

Prove the two growth formulations equivalent by dominating each fixed polynomial by a strictly larger power and choosing an integer exponent above a given real exponent for the converse. Do not replace eventual domination by an infinite subsequence.

### Growth reformulation for a fixed sequence

Let $a_n$ be a fixed real sequence indexed by the positive integers. In these two formulations, each threshold may depend on the exponent or the [polynomial](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) being tested, but the sequence may not change.

Suppose $n^q\le a_n$ eventually for every real $q$. Fix a real polynomial $p$ and choose a natural number $k$ strictly greater than its degree (take any positive $k$ if $p=0$). By [Mathlib, `Polynomial.isLittleO_atTop_of_degree_lt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Polynomial/Basic.lean#L79-L85), the polynomial is little-o of $X^k$ at $+\infty$. In particular, for all sufficiently large positive integers $n$,

$$
p(n)\le |p(n)|\le \tfrac12 n^k < n^k.
$$

The first hypothesis at exponent $k$ gives $n^k\le a_n$ eventually. Taking the larger of the two thresholds yields $p(n)<a_n$ for all sufficiently large $n$.

Conversely, suppose $p(n)<a_n$ eventually for every real polynomial $p$. Given a real $q$, choose a natural number $k\ge q$ and apply that hypothesis to $p=X^k$. For $n\ge1$, [monotonicity in the real exponent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L617-L619) and [agreement with natural powers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L61) give $n^q\le n^k$. Thus $n^q\le n^k<a_n$ eventually. This compares the two growth conditions; it does not establish either condition for polytope diameters.

### Padding the facet count by a polygon factor

Let $P$ be a positive-dimensional simple rational polytope with $f$ facets and connected ordinary graph. For any integer $r\ge3$, there is a rational polygon $Q_r$ with $r$ edges: take the convex hull of $(i,i^2)$ for $1\le i\le r$. The tangent to the parabola at each point supports the hull and contains no other listed point, so all $r$ are vertices. The polygon is two-dimensional, and the supporting line of each edge through two rational points gives a rational defining inequality.

The product $P\times Q_r$ has dimension $\dim(P)+2$ and is rational, by using the defining inequalities of both factors in their separate coordinates. Its nonempty faces are products of nonempty faces: maximizing a linear functional on the product amounts to maximizing its two coordinate functionals separately. In particular, the facets are exactly $A\times Q_r$ and $P\times B$ for facets $A$ of $P$ and $B$ of $Q_r$. There are $f+r$ facets. At each product vertex there are $\dim(P)$ incident facets of the first type and two of the second, so the product is simple.

Each ordinary edge of the product moves along an edge in just one factor. The ordinary graph is connected by walking in the two factors in turn. For a fixed polygon vertex $w$, any walk from $(u,w)$ to $(v,w)$ projects, after deleting stationary steps, to a walk from $u$ to $v$ in $P$. Conversely, a shortest walk in $P$ lifts with polygon coordinate fixed at $w$. Thus the distance for this pair equals the ordinary distance between $u$ and $v$, and the product diameter is at least that of $P$.

For a conditional application, suppose such polytopes $P_j$ exist at strictly increasing facet counts $n_j$, with $n_{j+1}\le n_j^A$ eventually for some fixed $A\gt1$. Suppose also that for every $\varepsilon\gt0$ their dimensions are eventually at most $n_j^\varepsilon$, and for every real $q$ their diameters are eventually at least $n_j^q$. For each sufficiently large $n$, take the largest $j$ with $n_j\le n-3$ and use $P_j\times Q_{n-n_j}$. This has exactly $n$ facets. The chosen $j$ tends to infinity, and $n-3\lt n_{j+1}\le n_j^A$ gives $n\le 2n_j^A$ for all sufficiently large $n$. Its dimension is at most $n_j^{\varepsilon/2}+2\le n^\varepsilon$ eventually. For $q\ge0$, the original diameter bound at exponent $A(q+1)$ gives a product diameter at least $n_j^{A(q+1)}\ge(n/2)^{q+1}\ge n^q$ eventually, which also covers negative exponents by using $q=0$. This fills the facet counts under the stated spacing condition; it does not construct the starting family or cover an arbitrary infinite subsequence.

## Sources

- F. Santos, "A counterexample to the Hirsch conjecture", *Annals of Mathematics* (2) 176 (2012), 383–412, Section 1 (Lemma 1.1, the bounds of Kalai–Kleitman and of Barnette and Larman, Conjecture 1.3), <https://doi.org/10.4007/annals.2012.176.1.7>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1006.2814v3. Its reference 25 is G. Kalai and D. J. Kleitman, "A quasi-polynomial bound for the diameter of graphs of polyhedra", *Bulletin of the American Mathematical Society* 26 (1992), 315–316.
- F. Santos, "A counterexample to the Hirsch conjecture", arXiv:1006.2814v3 (2011), Section 1 (Lemma 1.1, Conjecture 1.3), <https://doi.org/10.48550/arXiv.1006.2814>.
- I. Gleason and I. Hubard, "Products of abstract polytopes", *Journal of Combinatorial Theory, Series A* 157 (2018), 287–320, <https://doi.org/10.1016/j.jcta.2018.02.002>, read as [arXiv:1603.03585v1](https://arxiv.org/abs/1603.03585v1), Sections 1 and 4.2, for the Cartesian product of convex polytopes and its face ranks. The expansion note derives the rational polygon construction and the facet-count, distance, and spacing arguments.
- OpenAI, "Superpolynomial graph diameter of simple polytopes", preprint, November 24, 2026, abstract and Theorem 1.1 (Section 1), <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/paper.pdf>.
