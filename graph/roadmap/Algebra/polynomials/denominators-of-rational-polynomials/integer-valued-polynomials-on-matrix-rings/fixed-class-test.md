# A companion matrix tests the whole characteristic-polynomial class

Let $D$ be an integral domain with fraction field $K$ and let $p\in D[X]$ be monic of degree $n\ge1$. Let $C_p$ be its companion matrix. Write $f=g/d$ with $g\in D[X]$ and $0\ne d\in D$. The following conditions are equivalent:

- $f(M)$ has entries in $D$ for every $M\in M_n^p(D)$.
- $f(C_p)$ has entries in $D$.
- In $(D/dD)[X]$, the reduction of $p$ divides the reduction of $g$.
- The remainder on dividing $f$ by $p$ in $K[X]$ belongs to $D[X]$.

Equivalently, $\operatorname{Int}(M_n^p(D),M_n(D))=D[X]+pK[X]$. In particular, for $\deg f<n$ membership means $f\in D[X]$. No integral-closedness assumption is needed for this test.

## Depends on

- [Scalar polynomials taking integral matrix values](matrix-values.md)
- [Matrices with prescribed characteristic polynomial](prescribed-polynomial.md)
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

- [The common null ideal for a fixed characteristic polynomial](common-null-ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Uniqueness of quotient and remainder for a monic divisor](../../univariate-polynomial-arithmetic/monic-division-uniqueness.md)
- [Scalar multiplication and the monic remainder](../../univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/scalar-multiplication-and-the-monic-remainder.md)

## Expansion

Remaining results: compatibility of matrix evaluation with reduction modulo $dD$, the null ideal of the reduced companion matrix, and the coefficient test for divisibility of the numerator remainder by $d$.

## Sources

- G. Peruginelli, [*Integer-valued polynomials over matrices and divided differences*](https://doi.org/10.1007/s00605-013-0519-9), Monatsh. Math. 173 (2014), 559–571, §2, Lemma 2.2, pp. 561–562, and Remark 2.1, p. 562.
