# The interpolation cofactor determinant

Let $K$ be a field, $\ell\ge 0$ an integer and $X\subseteq K$ a set of $\ell+1$ distinct nodes. Prescribe arbitrary values $y_x\in K$ for $x\in X$, including the possibility that all are zero. Fix an integer $0\le j\le\ell$ and put $m=\ell-j$.

Set $f(t)=\prod_{x\in X}(t-x)$ and let $g\in K[t]$ be the unique polynomial of degree at most $\ell$ with $g(x)=y_x$ at every node. Take $\deg 0=-\infty$ and empty products to be $1$.

The order-$j$ cofactor $G_j(t)$ of $g$ is the determinant of the following $(2m+1)\times(2m+1)$ matrix over $K[t]$. For a row polynomial $h$, its first $2m$ entries are the coefficients of $h$ at powers $\ell+m,\ldots,j+1$, in descending order, viewed as constants in $K[t]$. Use zero for missing coefficients. The row order and final entries are as follows.

- For $k=m-1,\ldots,0$, take $h=t^k f$ and last entry $0$.
- For $k=m,\ldots,0$, take $h=t^k g$ and last entry $t^k$.

The degree slots stay fixed even when $\deg g < j$. For $m=0$ the first block and all coefficient columns are empty, leaving the matrix $[1]$.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Finite set](../../../../../SetTheory/finite-sets/finite-set.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Degree from the largest exponent](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/degree-from-the-largest-exponent/statement.md)
- [Lagrange interpolation over a field](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/lagrange-interpolation-over-a-field.md)
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

None.

## Expansion

Check the row and column indices against the two degree slots $\ell+1,\ell$, including the zero polynomial. Verify that the last column records the multiplier of $g$ and that the order $\ell$ gives the one-entry matrix.

## Related results

- [The shifted coefficient block for a subresultant](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/univariate-polynomial-subresultants/shifted-coefficient-block.md) describes the coefficient columns when $\deg g=\ell$. The fixed slots here also allow $\deg g < \ell$.

## Sources

The cofactor convention follows [reconstruction from a subresultant](subresultant-reconstruction.md). Its use with arbitrary data at every order is derived here. See the [credits for the selected order](cofactor-identity-at-every-order.md#sources).
