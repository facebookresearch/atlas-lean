# The center of a skew polynomial ring over a field

Let $K$ be a field, $\sigma$ a field automorphism, and $F=\{a\in K:\sigma(a)=a\}$. Write elements of $A=K[X;\sigma]$ with coefficients on the left, so $Xa=\sigma(a)X$. The center $Z(A)$ consists of the elements commuting with all of $A$.

If $\sigma$ has finite order $r$, put $Y=X^r$. Then

$$
Z(A)=F[Y].
$$

Here $F[Y]$ is the ordinary polynomial ring inside $A$ consisting of finite sums $\sum_{j\ge 0}b_jX^{rj}$ with $b_j\in F$. If $\sigma$ has infinite order, then $Z(A)=F$.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Subfield](../../../rings-and-fields/subfield.md)
- [Fixed subfield of a monoid action](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md)
- [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Univariate skew-polynomial Ore ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md)

## Proof depends on

- [Multiplication of skew monomials](monomial-products.md)
- [Moving a power of the skew variable past a polynomial](moving-a-power.md)
- [The twisted convolution product of skew polynomials](twisted-convolution.md)
- [The integer powers of a group element that equal the identity are the multiples of its order](../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md)
- Equality of skew polynomials by their coefficients, and commutation with the generators $X$ and the elements of $K$.

## Sources

- Heide Gluesing-Luerssen, [*Introduction to Skew-Polynomial Rings and Skew-Cyclic Codes*](https://arxiv.org/pdf/1902.03516v2), survey, arXiv:1902.03516v2 (4 March 2019), §2, Definition 2.1 and equation (2.1), p. 3, and Remark 2.3, p. 4.
- Book edition: Heide Gluesing-Luerssen, *Introduction to Skew-Polynomial Rings and Skew-Cyclic Codes*, Chapter 8 of [*Concise Encyclopedia of Coding Theory*](https://www.routledge.com/link/link/p/book/9781138551992), Chapman and Hall/CRC (2021) (not read; unverified).
- Mathlib: [SkewPolynomial.ext_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/SkewPolynomial/Basic.lean#L417 "SkewPolynomial.ext_iff") for coefficient comparison, [SkewPolynomial.C_mul_monomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/SkewPolynomial/Basic.lean#L279 "SkewPolynomial.C_mul_monomial") and [SkewPolynomial.monomial_mul_C](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/SkewPolynomial/Basic.lean#L283 "SkewPolynomial.monomial_mul_C") for the two products with a scalar, and [SkewPolynomial.X_mul_monomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/SkewPolynomial/Basic.lean#L330 "SkewPolynomial.X_mul_monomial") and [SkewPolynomial.monomial_mul_X](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/SkewPolynomial/Basic.lean#L320 "SkewPolynomial.monomial_mul_X") for the products with the variable.
