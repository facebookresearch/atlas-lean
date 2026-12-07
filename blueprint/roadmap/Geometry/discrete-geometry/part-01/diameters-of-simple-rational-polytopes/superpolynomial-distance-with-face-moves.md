# Do simple rational polytopes have superpolynomial distances with subpolynomially large face moves?

Use compact nonempty polytopes defined by finitely many linear half-space inequalities with rational coefficients in some basis of a finite-dimensional real vector space. The dimension is the affine span dimension, and facets are nonempty faces of dimension one less. A face is a convex extreme subset. A simple polytope has exactly its dimension many facets incident to each vertex. The vertices are extreme points. In the $m$-move graph two distinct vertices are adjacent if they belong to a common face of dimension at most $m$. Distances count edges, and the ordinary graph uses $m=1$.

This is the statement that for every integer sequence $m(n)>0$ with $m(n)\le n^\varepsilon$ eventually for every $\varepsilon>0$, there is a family $P_n$ with a linear objective and specified minimizing and maximizing vertices of distinct objective values for every $n$. Eventually $P_n$ is simple with connected ordinary graph and exactly $n$ facets, and its dimension is subpolynomial in the same sense. The $m(n)$-move distance from the maximizing to the minimizing vertex is eventually at least $n^q$ for every real $q$; the $m(n)$-move graph diameter also has this property. For every $0<\alpha<1$ and real $q$, eventually **all** vertex pairs whose absolute objective difference, divided by the full objective range, is at least $n^{-\alpha}$ have distance at least $n^q$.

Santos, who lets "$H(n,d)$ denote the maximum possible diameter of the graph of a $d$-polytope with $n$ facets" (Lemma 1.1), writes that "The best upper bounds we have for $H(n, d)$ in general are a quasi-polynomial one by Kalai and Kleitman [25] and one linear in fixed dimension", $H(n,d)\le n^{\log_2(d)+1}$ and, for $d\ge 3$, $H(n,d)\le \frac{2^{d-2}}{3}n$, that "In particular, no polynomial upper bound is known", and poses "Conjecture 1.3 (Polynomial Hirsch Conjecture). There is a polynomial $f(n)$ such that the diameter of every polytope with $n$ facets is bounded above by $f(n)$" (Section 1). A 2026 preprint claims a proof of the statement: OpenAI, "Superpolynomial graph diameter of simple polytopes", states in its abstract "We disprove the polynomial Hirsch conjecture. For every sufficiently large $n$, we construct a bounded simple rational polytope with exactly $n$ facets whose graph diameter grows faster than every fixed power of $n$. Its dimension grows more slowly than every positive power of $n$. For any prescribed subpolynomial $s(n)$, two vertices can remain superpolynomially far apart even when a single step may cross any face of dimension at most $s(n)$", and states it as its Theorem 1.1 (Section 1).

## Depends on

- [Simplex algorithm and the polytope model](../../../convex-geometry/linear-programming/simplex-algorithm.md)
- Bridge the finite rational half-space and finite convex-hull models; incidence of faces and distance in the graph with permitted moves.

## Proof depends on

A plan for a statement that no refereed source proves.

- [Comparing face-move and ordinary graph distances](face-move-distance-comparison.md)
- Analyze face moves in the constructed family and lower-bound the distance uniformly for all pairs with the normalized objective gap.

## Expansion

A plan for a statement that no refereed source proves.

The two formulations select the same kind of family and share the objective-gap clause. Endpoints have normalized gap one, so that clause implies the extremal distance bound; on the eventually connected graph, diameter is at least this distance. Thus the endpoint and diameter variants share one page.

### Polynomial overhead for logarithmic face moves

Let $P$ be a polytope with $n\ge2$ facets and a connected ordinary graph. For an integer $m\ge1$, write $d_1$ and $d_m$ for the ordinary and $m$-move distances. Each $m$-move can be replaced by at most $n2^m$ ordinary edges. Indeed, choose a common face $F$ of the move's endpoints, of dimension $k\le m$. The endpoints are distinct, so $k\ge1$, and they are vertices of $F$. Each facet of a proper face $F$ is the intersection of $F$ with a facet of $P$, so $F$ has at most $n$ facets; this bound is immediate if $F=P$. Every edge of $F$ is also an edge of $P$ (Harvey, Fact 1.2).

A one-dimensional face needs one edge. A two-dimensional face with $r$ facets is a polygon and its boundary cycle has diameter $\lfloor r/2\rfloor\le n$. For $k\ge3$, the fixed-dimension diameter bound cited by Santos gives a diameter at most $2^{k-2}r/3$ for a face with $r$ facets. Each of these bounds is at most $n2^m$. Applying the [walk replacement comparison](face-move-distance-comparison.md) gives, for every vertex pair,

$$
d_m(u,v)\le d_1(u,v)\le n2^m\,d_m(u,v).
$$

On a fixed family with exactly $n$ facets eventually, suppose $m(n)\le K\log_2 n$ eventually for a fixed real $K\gt0$. Then $n2^{m(n)}\le n^{K+1}$. For a fixed sequence of vertex pairs in that family, the two distances are therefore eventually at least $n^q$ for every real $q$ under exactly the same condition: to transfer an ordinary lower bound to face moves, use the ordinary bound at exponent $q+K+1$. The same argument applies to the two diameters by taking maxima, and to the uniform objective-gap clause **if the ordinary distance already satisfies it** for the same pairs and normalization. A diameter lower bound alone does not supply that clause. This estimate alone does not give a polynomial overhead for all subpolynomial allowances.

## Sources

- N. Harvey, *C&O 355: Mathematical Programming*, Fall 2010, [Lecture 11 notes](https://www.math.uwaterloo.ca/~harvey/F10/Lecture11Notes.pdf), Fact 1.2 (faces, facets, and edges of a face) and Section 2 (the diameter of a polygon).

- F. Santos, "A counterexample to the Hirsch conjecture", *Annals of Mathematics* (2) 176 (2012), 383–412, Section 1 (Lemma 1.1, the bounds of Kalai–Kleitman and of Barnette and Larman, Conjecture 1.3), <https://doi.org/10.4007/annals.2012.176.1.7>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1006.2814v3. Its reference 25 is G. Kalai and D. J. Kleitman, "A quasi-polynomial bound for the diameter of graphs of polyhedra", *Bulletin of the American Mathematical Society* 26 (1992), 315–316.
- F. Santos, "A counterexample to the Hirsch conjecture", arXiv:1006.2814v3 (2011), Section 1 (Lemma 1.1, Conjecture 1.3), <https://doi.org/10.48550/arXiv.1006.2814>.
- OpenAI, "Superpolynomial graph diameter of simple polytopes", preprint, November 24, 2026, abstract and Theorem 1.1 (Section 1), <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/paper.pdf>.
