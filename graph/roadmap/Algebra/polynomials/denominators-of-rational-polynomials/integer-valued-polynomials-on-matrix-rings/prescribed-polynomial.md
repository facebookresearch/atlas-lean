# Matrices with prescribed characteristic polynomial

Let $R$ be a commutative ring with identity and $n\ge1$. For a monic degree-$n$ polynomial $p\in R[X]$, write $M_n^p(R)$ for the set of matrices $M\in M_n(R)$ with $\det(XI_n-M)=p(X)$. More generally, for a set $\mathcal P$ of monic degree-$n$ polynomials, $M_n^{\mathcal P}(R)$ consists of matrices whose characteristic polynomial belongs to $\mathcal P$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Cayley–Hamilton theorem for endomorphisms of finite free modules](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/cayley-hamilton-theorem/aeval-self-charpoly.md)

## Proof depends on

None; this is a definition.

## Expansion


[An irreducible characteristic polynomial is determined by annihilation](irreducible-class-by-annihilation.md) gives a membership test when the prescribed polynomial is irreducible over the fraction field. The remaining step is the common-annihilator description for an arbitrary monic polynomial over a commutative ring, covered by [The common null ideal for a fixed characteristic polynomial](common-null-ideal.md).

## Sources

- G. Peruginelli, [*Integer-valued polynomials over matrices and divided differences*](https://doi.org/10.1007/s00605-013-0519-9), Monatsh. Math. 173 (2014), 559–571, §2, Definition 2.1 for the sets over a domain, and Lemma 2.1, p. 561, for the class over a commutative ring.
