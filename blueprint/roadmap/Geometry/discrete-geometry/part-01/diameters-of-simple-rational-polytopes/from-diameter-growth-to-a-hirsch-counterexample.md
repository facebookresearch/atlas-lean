# From diameter growth to a polynomial Hirsch counterexample

A counterexample to a candidate polynomial is a polytope and a pair of vertices whose shortest-path distance exceeds the proposed bound. The polytope and pair may depend on the candidate polynomial. This differs from establishing a family whose diameters eventually exceed *each* polynomial.

## Depends on

- [The polynomial Hirsch conjecture](polynomial-hirsch-conjecture.md)
- [Do the ordinary diameters of simple rational polytopes exceed every polynomial?](ordinary-graph-diameter-beats-all-polynomials.md)

## Attaining the diameter

In a nonempty finite connected graph, the set of distances of vertex pairs is a nonempty finite set of finite integers. Its maximum $D$ is therefore attained by some pair $u,v$. A pair may have $u=v$; in a one-vertex graph $D=0$. For any real threshold $B$, the inequality $D>B$ is equivalent to the existence of a pair at distance greater than $B$. Connectivity matters here: no pair is used to witness a bound by assigning an infinite distance to vertices in different components.

## Refuting a uniform polynomial bound

Assume a family $P_n$ consists, for all sufficiently large $n$, of simple rational polytopes with connected ordinary graphs and exactly $n$ facets. Suppose that for every fixed real polynomial $p$, the diameters $D(P_n)$ eventually exceed $p(n)$. Fix one $p$ and choose $n$ past both the structural threshold and the threshold for this $p$ in the same family. By attainment there is a pair of vertices of $P_n$ at distance $D(P_n)>p(n)=p(f(P_n))$. This refutes the bound $p$; since $p$ was arbitrary, no uniform polynomial bound holds even on this class. The argument uses the ordinary graph, not a lower bound on distance in a graph that permits fewer moves than ordinary edges.

Equivalently, it is enough to produce a connected simple rational polytope and a violating pair for each bound $C(f(P)+1)^e$, with natural numbers $C,e$. Each of these bounds is a polynomial. Conversely, for $f\ge0$, any real polynomial of degree at most $e$ is at most $C(f+1)^e$ if $C$ is at least the sum of the absolute values of its coefficients. This equivalence does not require a simultaneous counterexample to all bounds.

## Sources

- F. Santos, “A counterexample to the Hirsch conjecture,” *Annals of Mathematics* (2) 176 (2012), 383–412, Section 1, Lemma 1.1 and Conjecture 1.3 (the diameter and the proposed uniform bound). <https://doi.org/10.4007/annals.2012.176.1.7>. Locators are those of [arXiv:1006.2814v3](https://arxiv.org/abs/1006.2814v3).
- Mathlib, [`SimpleGraph.exists_edist_eq_ediam_of_finite` and `SimpleGraph.connected_iff_ediam_ne_top`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Diam.lean#L213-L224), for attainment and finiteness in the connected nonempty finite case.
- OpenAI, “Superpolynomial graph diameter of simple polytopes,” November 24, 2026, [Theorem 1.1 and the following paragraph](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/paper.pdf). This unrefereed preprint proposes the family used in the conditional argument above. The deduction does not establish that such a family exists.
