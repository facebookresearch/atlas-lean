# Testing a family of characteristic polynomials modulo the denominator

Let $D$ be an integral domain with fraction field $K$, let $n\ge1$, and let $\mathcal P$ be any set of monic polynomials of degree $n$ over $D$. Write $f=g/d\in K[X]$ with $g\in D[X]$ and $d\in D\setminus\{0\}$. Then $f$ is integer-valued on $M_n^{\mathcal P}(D)$ if and only if, for every $p\in\mathcal P$, the reduction of $g$ is divisible by the reduction of $p$ in $(D/dD)[X]$. Taking all monic polynomials of degree $n$ tests $\operatorname{Int}(M_n(D))$.

## Depends on

- [Fraction classes of an integral domain form a field](../../../rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Monic polynomials of fixed degree](../../univariate-polynomial-arithmetic/monic-polynomials-of-fixed-degree/statement.md)
- [Scalar polynomials taking integral matrix values](matrix-values.md)
- [Matrices with prescribed characteristic polynomial](prescribed-polynomial.md)
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

- [A companion matrix tests the whole characteristic-polynomial class](fixed-class-test.md)

## Expansion

The equivalence between integer-valuedness on the union $M_n^{\mathcal P}(D)$ and integer-valuedness on each class $M_n^p(D)$ for $p\in\mathcal P$, as in Peruginelli, Proposition 2.1, p. 562 (not read; unverified).

## Sources

- G. Peruginelli, [*Integer-valued polynomials over matrices and divided differences*](https://doi.org/10.1007/s00605-013-0519-9), Monatsh. Math. 173 (2014), 559–571, §2, Proposition 2.1, p. 562, and Remark 2.2, (3), p. 563.
