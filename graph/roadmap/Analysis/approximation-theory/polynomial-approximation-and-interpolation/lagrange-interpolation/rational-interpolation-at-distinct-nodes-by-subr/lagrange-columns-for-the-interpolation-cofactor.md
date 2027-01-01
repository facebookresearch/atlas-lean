# Lagrange columns for the interpolation cofactor

Let $K$ be a field, $\ell\ge 0$ an integer and $X\subseteq K$ a set of $\ell+1$ distinct nodes. Prescribe arbitrary values $y_x\in K$ for $x\in X$, including the possibility that all are zero. Fix an integer $0\le j\le\ell$ and put $m=\ell-j$.

Let $G_j(t)$ be the interpolation cofactor determinant, with degree slots $\ell+1,\ell$ and $\deg 0=-\infty$. For $x\in X$ and integers $0\le k\le m$, use a separate variable $s$ to define

$$
L_x(s)=\prod_{u\in X\setminus\{x\}}\frac{s-u}{x-u},
\qquad
r_k(s)=\sum_{x\in X}x^k y_x L_x(s)\quad(0\le k\le m).
$$

Take $0^0=1$ and empty products to be $1$. Write $[s^b]r_k$ for the coefficient of $s^b$, zero if absent.

Then $G_j(t)$ equals the determinant of the $(m+1)\times(m+1)$ matrix over $K[t]$ with rows indexed by $k=m,\ldots,0$ in that order. Its first $m$ columns have entries $[s^b]r_k$ for $b=\ell,\ldots,j+1$ in decreasing order. Its last column has entries $t^k$. When $j=\ell$ this matrix is $[1]$.

## Depends on

- [The interpolation cofactor determinant](interpolation-cofactor-determinant.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [First barycentric formula](../../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/barycentric-interpolation/first-barycentric-formula.md), for the Lagrange basis sum.
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Degree gives Euclidean division over a field](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/euclidean-division-over-a-field.md)
- [Lagrange interpolation over a field](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/lagrange-interpolation-over-a-field.md)

## Expansion

Check that reduction modulo the node polynomial gives precisely $r_k$, and that the row operations preserve the final column. Verify the determinant of the discarded block, including the empty block.

## Sources

This reduction is derived here with the [cofactor convention](interpolation-cofactor-determinant.md). See the [credits for the selected order](cofactor-identity-at-every-order.md#sources).
