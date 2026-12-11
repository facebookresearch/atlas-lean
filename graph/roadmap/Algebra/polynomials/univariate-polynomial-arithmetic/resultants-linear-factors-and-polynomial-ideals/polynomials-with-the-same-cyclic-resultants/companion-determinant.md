# A determinant of a companion-matrix power computes a cyclic resultant

Let $f=a_0X^d+a_1X^{d-1}+\cdots+a_d$ have positive degree $d$ over $\mathbb C$, with $a_0\ne0$. Take the companion matrix $A$ for $f/a_0$: its first $d-1$ columns have ones immediately below the diagonal and zeros elsewhere, and its last column, from top to bottom, is $(-a_d/a_0,\ldots,-a_1/a_0)^{\mathsf T}$. Then for every integer $m\ge1$,

$$r_m(f)=a_0^m\det(A^m-I_d).$$

This formula uses the power of the normalized companion matrix and retains the factor from the leading coefficient of $f$. It holds even at an index where the determinant vanishes.

## Depends on

- [The cyclic resultant sequence of a polynomial](cyclic-sequence.md)
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [Characteristic polynomial of an operator](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md)

## Proof depends on

- [Reading cyclic resultants from the roots](root-product.md)

## Expansion

Identify the eigenvalues with algebraic multiplicity in the companion determinant of Hillar, §3, pp. 9–10, (3.1)–(3.2).

## Related results

- [Evaluation at the roots of a split polynomial computes the resultant](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-product-of-evaluations.md)

## Sources

- Christopher J. Hillar, [*Cyclic Resultants*](https://arxiv.org/pdf/math/0401220v3), J. Symbolic Comput. 39 (2005), 653–669; arXiv:math/0401220v3, §3, matrix at the bottom of p. 9 and (3.1)–(3.2), p. 10.
