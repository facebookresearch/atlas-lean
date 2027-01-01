# A determinant of a companion-matrix power computes a cyclic resultant

Let $f=a_0X^d+a_1X^{d-1}+\cdots+a_d$ have positive degree $d$ over $\mathbb C$, with $a_0\ne0$. Take the companion matrix $A$ for $f/a_0$: its first $d-1$ columns have ones immediately below the diagonal and zeros elsewhere, and its last column, from top to bottom, is $(-a_d/a_0,\ldots,-a_1/a_0)^{\mathsf T}$. Then for every integer $m\ge1$,

$$r_m(f)=a_0^m\det(A^m-I_d).$$

This formula uses the power of the normalized companion matrix and retains the factor from the leading coefficient of $f$. It holds even at an index where the determinant vanishes.

## Depends on

- [The cyclic resultant sequence of a polynomial](cyclic-sequence.md)
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Reading cyclic resultants from the roots](root-product.md)
- [Characteristic polynomial of an operator](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md)

## Related results

- [Evaluation at the roots of a split polynomial computes the resultant](../resultant-as-a-product-of-evaluations.md)

## Sources

- Christopher J. Hillar, [*Cyclic Resultants*](https://arxiv.org/pdf/math/0401220v3), J. Symbolic Comput. 39 (2005), 653–669; arXiv:math/0401220v3, §3, matrix at the bottom of p. 9 and (3.1)–(3.2), p. 10.
