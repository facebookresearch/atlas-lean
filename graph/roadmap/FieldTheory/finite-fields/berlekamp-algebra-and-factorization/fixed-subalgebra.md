# The Berlekamp subalgebra

Let $F$ be a field of cardinality $q$ and $f\in F[X]$ a monic square-free polynomial of positive degree. Here square-free means that no monic irreducible factor occurs twice. Inside $E=F[X]/(f)$, the **Berlekamp subalgebra** is the fixed subalgebra of the $q$-power endomorphism:

$$
B_f=\{z\in E:z^q=z\}.
$$

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [The Galois field with pⁿ elements](../finite-field-existence.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Finitely generated algebra](../../../RingTheory/algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md)
- [The cardinal-power endomorphism of a finite-field algebra](frobenius-over-the-base-field.md)

## Proof depends on

None; this is a definition.

## Remarks

The [equalizer of two algebra maps](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Subalgebra/Basic.lean#L1051 "AlgHom.equalizer") is a general construction; the two maps in this definition are the cardinal-power endomorphism and the identity on the polynomial quotient.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (16 June 2008), §20.5, opening definition, p. 538; Theorems 16.6 (p. 425) and 19.7 (p. 512) for the fixed subalgebra and its endomorphism.
