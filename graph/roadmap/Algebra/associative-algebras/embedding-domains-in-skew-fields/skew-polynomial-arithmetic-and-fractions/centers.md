# Centers for a twist of finite order

Let $K$ be a field and $\sigma$ an automorphism of order $r<\infty$. Put $F=\{a\in K:\sigma(a)=a\}$ and $Y=X^r$. Inside the skew polynomial and skew Laurent polynomial rings with $Xa=\sigma(a)X$, the centers are respectively

$$
Z(K[X;\sigma])=F[Y],\qquad Z(K[X^{\pm1};\sigma])=F[Y,Y^{-1}].
$$

Here the center is the subring of elements commuting with every element of the given ring.

## Depends on

- [Fixed subfield of a monoid action](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md)
- [Field](../../../rings-and-fields/field.md)
- [Subfield](../../../rings-and-fields/subfield.md)
- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Univariate skew-polynomial Ore ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md)
- [Skew Laurent polynomials with an invertible variable](skew-laurent-ring.md)

## Proof depends on

- [Multiplication of skew monomials](monomial-products.md)
- [Moving a power of the skew variable past a polynomial](moving-a-power.md)
- [Skew Laurent polynomials with an invertible variable](skew-laurent-ring.md)

## Expansion

The coefficient comparison of Remark 2.3 tests commutation both with the variable and with every scalar: it must force fixed coefficients and exponents divisible by the order of the twist, including negative exponents in the Laurent case. For the fixed-subfield construction see [Fixed subfield of a monoid action](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md).

## Sources

- Heide Gluesing-Luerssen, [*Introduction to Skew-Polynomial Rings and Skew-Cyclic Codes*](https://arxiv.org/pdf/1902.03516v2), survey, arXiv:1902.03516v2 (4 March 2019), §2, Remark 2.3, p. 4, for the polynomial center.
- Xavier Caruso, [*A theory of residues for skew rational functions*](https://doi.org/10.5802/jep.169), *Journal de l’École polytechnique — Mathématiques* 8 (2021), 1159–1192, §1, p. 1161, immediately after equation (4), for the Laurent center and its variable.
