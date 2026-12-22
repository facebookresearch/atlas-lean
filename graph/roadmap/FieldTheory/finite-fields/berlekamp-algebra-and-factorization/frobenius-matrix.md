# The Berlekamp matrix and its row null space

Let $f$ be monic and square-free of degree $n>0$ over the finite field $F$ with $q$ elements, and put $\xi=[X]$ in $E=F[X]/(f)$. Use row coordinates in the basis $(1,\xi,\ldots,\xi^{n-1})$. For $0\le j<n$, make row $j$ of an $n\times n$ matrix $Q$ the coordinate row of $\xi^{q j}-\xi^j$ in $E$. Then the coordinate rows of $B_f$ are exactly

$$
\{v\in F^{1\times n}:vQ=0\}.
$$

Taking any basis of this left null space and converting its rows back to polynomial classes gives a basis of $B_f$. Here $Q$ already represents Frobenius **minus** the identity.

## Depends on

- [The cardinal-power endomorphism of a finite-field algebra](frobenius-over-the-base-field.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [The Berlekamp subalgebra](fixed-subalgebra.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [First isomorphism theorem for modules](../../../Algebra/modules/first-isomorphism-theorem-modules.md)
- [Any two bases are indexed by sets of the same cardinality](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/mk-eq-mk-of-basis.md)

## Proof depends on

- [The cardinal-power endomorphism of a finite-field algebra](frobenius-over-the-base-field.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [The Berlekamp subalgebra](fixed-subalgebra.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [Existence of the reduced row echelon form](../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Expansion

- Prove that the [power basis of the monic quotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdjoinRoot.lean#L737 "AdjoinRoot.powerBasis'") $S=(1,\xi,\ldots,\xi^{n-1})$ is an $F$-basis of $E$ (stated without proof in Shoup, 2008, Section 20.5, p. 539).
- Prove that for every $\alpha\in E$, $\operatorname{Vec}_S(\alpha^q-\alpha)=\operatorname{Vec}_S(\alpha)Q$, where $\operatorname{Vec}_S$ denotes the coordinate row in $S=(1,\xi,\ldots,\xi^{n-1})$ (Shoup, 2008, Section 20.5, Stage 1, p. 539, and Section 14.2, equation (14.2), pp. 382–383).

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (16 June 2008), §20.5, Stage 1, p. 539, and Algorithm B1, p. 540; §14.2 for the row-vector convention.
