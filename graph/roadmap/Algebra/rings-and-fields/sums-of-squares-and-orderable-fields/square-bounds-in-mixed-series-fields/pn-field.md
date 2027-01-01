# The P_m condition on a field

Let $m$ be a nonnegative integer and set $b=2^{m+1}$. For a field $M$, let $p(M)$ be the least positive integer bounding the number of squares needed to express every finite sum of squares in $M$, or $\infty$ if no such integer exists. A field $K$ is a $\mathcal P_m$-field if $p(K(X))\le b$, where $X$ is an indeterminate and $K(X)=\operatorname{Frac}(K[X])$, and the following requirement holds. For every finitely generated field extension $E/K$ of transcendence degree one with $p(E)>b$, there is a unital subring $H\subseteq E$ with fraction field $E$, finitely many maximal ideals, and every finitely generated ideal principal, such that:

- For every $h_1,\ldots,h_{b-1}\in H$, the element $1+\sum_{i=1}^{b-1}h_i^2$ is invertible in $H$.
- For some $h_1,\ldots,h_b\in H$, the element $1+\sum_{i=1}^{b}h_i^2$ belongs to every maximal ideal of $H$.
- Every unit of $H$ that is a finite sum of squares in $E$ is a sum of at most $b$ squares in $E$.

## Depends on

- [Finite sums of squares](../sum-of-squares.md)
- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Fraction classes of an integral domain form a field](../../integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Transcendence degree](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/transcendence-degree.md)

## Proof depends on

None.

## Sources

- Karim Johannes Becher and Marco Zaninelli, *Bounding the Pythagoras number of a field by $2^n+1$*, Journal of Pure and Applied Algebra 228 (2024), no. 6, article 107573, doi:10.1016/j.jpaa.2023.107573; arXiv:2210.02384v2, Section 4, p. 13, definition preceding Example 4.4; Section 3, p. 8, definitions of square-effectiveness of order $n$ and $n$-effectiveness; Section 2, p. 5, definition of $p^*(H)$.
