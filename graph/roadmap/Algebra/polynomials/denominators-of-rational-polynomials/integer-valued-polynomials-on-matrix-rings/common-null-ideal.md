# The common null ideal for a fixed characteristic polynomial

Let $R$ be a commutative ring with identity, let $n\ge1$, and fix a monic $p\in R[X]$ of degree $n$. The scalar polynomials in $R[X]$ that evaluate to the zero matrix at every $M\in M_n^p(R)$ form exactly the principal ideal $(p)$. Thus this is the intersection of the null ideals of those matrices, not a claim that each matrix in the class has null ideal $(p)$.

## Depends on

- [Matrices with prescribed characteristic polynomial](prescribed-polynomial.md)
- [Ideal of a ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Cayley–Hamilton theorem for endomorphisms of finite free modules](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/cayley-hamilton-theorem/aeval-self-charpoly.md)
- [The null ideal of a companion matrix](companion-matrix-null-ideal.md)

## Expansion

In Peruginelli’s proof of Lemma 2.1 (§2, p. 561), Cayley–Hamilton shows that every multiple of $p$ vanishes on the entire class. The companion-matrix null-ideal lemma gives the reverse inclusion: a polynomial that vanishes on the class must vanish on the companion matrix of $p$, so it is a multiple of $p$. The remaining prerequisite is the prescribed-characteristic-polynomial setup that places the companion matrix in the class.

## Sources

- G. Peruginelli, [*Integer-valued polynomials over matrices and divided differences*](https://doi.org/10.1007/s00605-013-0519-9), Monatsh. Math. 173 (2014), 559–571, §2, Lemma 2.1, p. 561, including the companion-matrix input in its proof.
