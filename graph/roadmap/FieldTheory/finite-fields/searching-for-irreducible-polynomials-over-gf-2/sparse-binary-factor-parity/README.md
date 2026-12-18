# Factor-count parity for sparse binary polynomials

Within this family, the degree modulo eight determines whether the number of irreducible binary factors is odd or even. An even count excludes irreducibility; an odd count alone does not certify it. The proof computes an integer discriminant before reducing it modulo eight.

## The family and the parity test

- [The allowed exponents and the zero–one lift](allowed-exponents.md)
- [Factor parity from the discriminant of a monic lift](stickelberger-swan.md)
- [Bluher’s factor-count parity theorem](factor-parity.md)

## Computing the discriminant of the lift

- [The signed resultant identity for the zero–one lift](signed-resultant.md)
- [The coefficients that survive modulo eight](auxiliary-coefficients.md)
- [When only the diagonal contributes modulo eight](off-diagonal-products.md)
- [The auxiliary resultant is one modulo eight](unit-resultant.md)
- [The discriminant residues of the zero–one lift](lift-discriminant.md)

## Related results

- [Inverse test succeeds exactly for irreducible moduli](../passes-inverse-test-iff-irreducible.md) and [Exhaustive search returns an irreducible binary modulus](../find-irreducible-modulus-spec.md) test irreducibility directly, without this support restriction.
- [A basis of the fixed algebra counts irreducible factors](https://github.com/facebookresearch/atlas-lean/blob/e28ce4761f48ad0e462db9f5215d4e7e8ab34cce/graph/roadmap/FieldTheory/finite-fields/berlekamp-algebra-and-factorization/dimension-counts-the-factors.md) counts factors using a fixed algebra rather than a discriminant residue.
- [Resultant as a Sylvester determinant](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-sylvester-determinant.md) gives the determinant used for computing a resultant.
- [Number-field discriminant modulo four (embedding determinant)](https://github.com/facebookresearch/atlas-lean/blob/234d589053365ddaab6c6ca9b649fc37e729bd1b/MathlibExt/NumberTheory/NumberField/StickelbergerDiscriminant.lean#L86-L87) and [Number-field discriminant modulo four (integral basis)](https://github.com/facebookresearch/atlas-lean/blob/f7298b0b259af554aa51517f25db5cf80ed3f2fb/MathlibExt/NumberTheory/NumberField/StickelbergerFieldDiscriminant.lean#L46-L47) concern number fields: their discriminants are zero or one modulo four. Neither is the Stickelberger–Swan criterion for binary polynomials.

## Sources

- A. W. Bluher, [*A Swan-like Theorem*](https://arxiv.org/pdf/math/0406538v2), Finite Fields and Their Applications 12 (2006), 128–138; arXiv:math/0406538v2, §1, (1) and main theorem, pp. 1–2; the Stickelberger–Swan theorem recalled in §2, p. 3; §3, (3) and the computation, pp. 3–4; §4, Lemmas 4.1 and 4.4, pp. 4 and 7–9.
