# The center of a skew Laurent polynomial ring over a field

Let $K$ be a field and $\sigma$ an automorphism of finite order $r$. Set $F=\{a\in K:\sigma(a)=a\}$ and $Y=X^r$. In the skew Laurent polynomial ring $B=K[X^{\pm1};\sigma]$, coefficients are on the left and

$$
Xa=\sigma(a)X,\qquad X^{-1}a=\sigma^{-1}(a)X^{-1}\qquad(a\in K).
$$

The center, the subring of elements commuting with every element of $B$, is

$$
Z(B)=F[Y,Y^{-1}].
$$

This is the ordinary Laurent polynomial ring inside $B$ consisting of finite sums $\sum_{j\in\mathbb Z} b_jX^{rj}$ with $b_j\in F$.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Subfield](../../../rings-and-fields/subfield.md)
- [Fixed subfield of a monoid action](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md)
- [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Skew Laurent polynomials with an invertible variable](skew-laurent-ring.md)
- [A coefficient test for central skew Laurent polynomials](coefficient-test-for-laurent-centrality.md)

## Proof depends on

- [The integer powers of a group element that equal the identity are the multiples of its order](../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md)
- Cancellation of a nonzero coefficient in a field, and equality of automorphisms by equality on every scalar.

## Related results

- [The center of a skew polynomial ring over a field](center-of-the-skew-polynomial-ring.md) treats nonnegative exponents and also covers twists of infinite order.

## Sources

- Xavier Caruso, [*A theory of residues for skew rational functions*](https://doi.org/10.5802/jep.169), *J. Éc. polytech. Math.* **8** (2021), 1159–1192, §1, p. 1161, equations (3) and (4) and the description of the center immediately after (4).
- Per Bäck and Johan Richter, [*Simplicity of non-associative skew Laurent polynomial rings*](https://doi.org/10.1017/S0013091524000683), *Proc. Edinburgh Math. Soc.* **68** (2025), 1–15, Proposition 4.2 and equations (4.1)–(4.5), pp. 10–11, for the coefficient conditions.
- Mathlib: [SkewMonoidAlgebra.single_mul_single](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/SkewMonoidAlgebra/Basic.lean#L1041 "SkewMonoidAlgebra.single_mul_single") for the monomial product with the integer action by powers of $\sigma$, and [SkewMonoidAlgebra.ext](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/SkewMonoidAlgebra/Basic.lean#L228 "SkewMonoidAlgebra.ext") for equality by coefficients in that associative case.
