# Smallest eigenvalue of a narrow-arc concentration matrix

Fix $n\ge0$ and, for $0<\delta<\pi$, let $T_\delta$ be the $(n+1)\times(n+1)$ matrix with entries $(T_\delta)_{jk}=(2\pi)^{-1}\int_{-\delta}^{\delta}e^{i(j-k)\theta}\,d\theta$, so that $\bar c^{\,\top}T_\delta c=(2\pi)^{-1}\int_{-\delta}^{\delta}\bigl|\sum_jc_je^{-ij\theta}\bigr|^2d\theta$. Let $m_n$ be the infimum of $\int_{-1}^1|p|^2$ over monic polynomials $p$ of degree $n$ with complex coefficients. Then

$$
\lambda_{\min}(T_\delta)\sim\frac{m_n}{2\pi\binom{2n}{n}}\,\delta^{2n+1}\qquad(\delta\downarrow0).
$$

## Depends on

- Monic polynomials of degree $n$ and the integral of $|p|^2$ over $[-1,1]$ (plain text).

## Proof depends on

- [Eigenbasis expansion of the Rayleigh form](../../../operator-theory/eigenvalue-inequalities/courant-fischer-min-max-theorem/rayleigh-form-eq-expansion.md): the eigenbasis expansion of the Rayleigh form of a self-adjoint operator.
- [Real-line integral under scalar dilation](../../../../MeasureTheory/haar-measure/real-line-integral-under-scalar-dilation.md): the change of variable $\theta=\delta u$.
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): the derivative of the complex exponential, giving $(e^{i\theta}-1)/(i\theta)\to1$ uniformly as $\theta\to0$.
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md): a nonzero polynomial has finitely many roots, so the monomials are independent in $L^2(-1,1)$.
- [Spectral theorem for Hermitian matrices](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md): a Hermitian matrix has an orthonormal eigenbasis, so its least eigenvalue is the minimum of its Rayleigh quotient over nonzero vectors.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): a continuous function on a compact set attains its minimum.
- [Least squared $L^2(-1,1)$ norm of a monic polynomial](../../../../Algebra/orthogonal-polynomials/shifted-legendre-polynomials/least-squared-l2-norm-of-a-monic-polynomial.md): the least value $m_n$ is attained, by the monic Legendre polynomial, and is positive.
- [Vandermonde's identity](../../../../Combinatorics/binomial-coefficients/binomial-sums/vandermonde-identity.md): Vandermonde's identity, giving $\sum_j\binom nj^2=\binom{2n}n$.
- The operator norm of a finite matrix is at most the square root of the sum of the squared moduli of its entries (plain text).
- The chord bound $|e^{i\theta}-1|\le|\theta|$ for real $\theta$, which gives $|h(\theta)|\le1$ (Mathlib, `Real.norm_exp_I_mul_ofReal_sub_one_le`).

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
