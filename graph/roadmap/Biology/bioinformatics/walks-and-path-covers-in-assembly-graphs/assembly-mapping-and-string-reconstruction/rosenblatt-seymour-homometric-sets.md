# Rosenblatt-Seymour structure of homometric sets (partial digest)

Two finite sets of integers have the same multiset of pairwise differences, the ambiguity in the partial digest problem, exactly when their generating polynomials factor as u(x)v(x) and ±x^m u(x)v(1/x) with integer Laurent polynomials u and v.

For a finite set $S\subseteq\mathbb Z$ let $S(x)=\sum_{s\in S}x^s$, a Laurent polynomial with $0/1$ coefficients, and let $\Delta S$ be the multiset $\{s-s':s,s'\in S\}$, so that $\Delta S$ is encoded by $S(x)S(x^{-1})$. Sets $A,B$ are homometric if $\Delta A=\Delta B$.

**Theorem (Rosenblatt–Seymour, 1982).** Under the hypotheses above, $A$ and $B$ are homometric if and only if there are Laurent polynomials $u,v$ with integer coefficients, an integer $m$ and a sign $\epsilon\in\{\pm1\}$ such that

$$
A(x)=u(x)\,v(x),\qquad B(x)=\epsilon\,x^{m}\,u(x)\,v(x^{-1}).
$$

Sufficiency is immediate from $A(x)A(x^{-1})=u(x)u(x^{-1})v(x)v(x^{-1})=B(x)B(x^{-1})$. Necessity uses unique factorization in $\mathbb Z[x,x^{-1}]$; the factors may have negative coefficients, which is what allows homometric pairs that are neither translates nor reflections, such as $\{0,1,4,10,12,17\}$ and $\{0,1,8,11,13,17\}$.

## Depends on

None.

## Proof depends on

- [Laurent polynomials over a unique factorization domain](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/unique-factorization-monoid.md)
- [Every principal ideal domain is a unique factorization domain](../../../../RingTheory/factorization-domains/principal-ideal-domain-is-unique-factorization-domain.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Difference multisets and generating functions A(x)A(1/x).
2. Factorization of Laurent polynomials and the homometry criterion.
3. Consequences for the number of partial digest solutions.

## Sources

- [J. Rosenblatt and P. D. Seymour, *The Structure of Homometric Sets*, SIAM Journal on Algebraic Discrete Methods (1982)](https://doi.org/10.1137/0603035)
