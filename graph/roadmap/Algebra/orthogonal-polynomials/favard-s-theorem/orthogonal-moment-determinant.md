# Moment determinants for a monic orthogonal family

Let $u\colon\mathbb R[x]\to\mathbb R$ be linear, and let $T_i$ be monic of degree $i$ for every $i\ge0$. Assume $u(T_iT_j)=0$ whenever $i\ne j$, without assuming that the diagonal values are nonzero. Then for every integer $m\ge0$,

$$
\det\bigl(u(x^{i+j})\bigr)_{0\le i,j\le m}=\prod_{i=0}^{m}u(T_i^2).
$$

Thus $u$ is quasi-definite, meaning all these moment matrices are nonsingular, if and only if $u(T_i^2)\ne0$ for every $i$. No positivity of $u$ is required.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) and [linear map](../../modules/linear-map.md), over $\mathbb R$.
- [Finite Hankel matrix](../../../LinearAlgebra/special-matrices/hankel-matrices/hankel-fin.md), here of size $m+1$.

## Proof depends on

- [Leading coefficient of a polynomial](../../polynomials/univariate-polynomial-arithmetic/degree-from-the-largest-exponent/leading-coefficient-of-a-polynomial.md), for the unit diagonal of the coefficient matrix.
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for invariance under adding a multiple of one row or column to another and for the determinant of a diagonal matrix.

## Sources

M. Alfaro, F. Marcellán, A. Peña and M. L. Rezola, for the convention on quasi-definiteness (not read; unverified). The determinant identity and equivalence are derived here.
