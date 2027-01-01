# The first nonzero coefficient of a polynomial Wronskian

Let $K$ be a field of characteristic zero and let $g_1,\ldots,g_\ell\in K[X]$ be nonzero, with $\ell\ge 1$. For each $j$, write $a_jX^{d_j}$ for the nonzero term of $g_j$ with least exponent. Suppose the $d_j$ are pairwise distinct, in any order. Set

$$
W=\det\bigl(g_j^{(i)}\bigr)_{0\le i<\ell,\,1\le j\le\ell},
\qquad N=\sum_{j=1}^\ell d_j-\binom{\ell}{2},
$$

where the derivatives are ordinary formal derivatives starting with $g_j^{(0)}=g_j$. Then $N\ge 0$, every coefficient of $W$ below degree $N$ vanishes, and

$$
[X^N]W=\left(\prod_{j=1}^\ell a_j\right)
\left(\prod_{1\le i<j\le\ell}(d_j-d_i)\right)\ne 0.
$$

The differences are integers mapped into $K$ in the given column order.

## Depends on

- [Field](../../../../rings-and-fields/field.md), here with the natural map $\mathbb Z\to K$ injective.
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Wronskian of a finite family of polynomials](../polynomial-wronskian.md), with the matrix transposed.

## Proof depends on

- `Polynomial.iterate_derivative_sum` in `Mathlib.Algebra.Polynomial.Derivative`, for expanding each derivative column as a sum over monomials.
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for linearity in each column.
- [Wronskian of a family of monomials](../wronskian-of-a-family-of-monomials.md), including zero determinants when chosen exponents repeat.

## Sources

[Conventions for the ordinary Wronskian](README.md#conventions-for-the-ordinary-wronskian). The coefficient formula for polynomials with higher terms is derived here. In contrast, `SecantConjecture.wronskian_coeff_top` in `MathlibExt.AlgebraicGeometry.SecantConjecture.PolynomialWronskian` treats an upper degree bound over $\mathbb C$.
