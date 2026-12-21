# The common null ideal for a fixed characteristic polynomial

Let $R$ be a commutative ring with identity, let $n\ge1$, and fix a monic $p\in R[X]$ of degree $n$. The scalar polynomials in $R[X]$ that evaluate to the zero matrix at every $M\in M_n^p(R)$ form exactly the principal ideal $(p)$. Thus this is the intersection of the null ideals of those matrices, not a claim that each matrix in the class has null ideal $(p)$.

## Depends on

- [Matrices with prescribed characteristic polynomial](prescribed-polynomial.md)
- [Ideal of a ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Cayley–Hamilton theorem for endomorphisms of finite free modules](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/cayley-hamilton-theorem/aeval-self-charpoly.md)

## Expansion

Peruginelli’s proof of Lemma 2.1 (p. 561) needs Cayley–Hamilton for every matrix in the class and the exact null ideal $(p)$ of the companion matrix for the reverse inclusion.

## Sources

- G. Peruginelli, [*Integer-valued polynomials over matrices and divided differences*](https://doi.org/10.1007/s00605-013-0519-9), Monatsh. Math. 173 (2014), 559–571, §2, Lemma 2.1, p. 561, including the companion-matrix input in its proof.
