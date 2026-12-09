# Convergence of MINRES for positive definite matrices

Let $A$ be a real symmetric positive definite $n\times n$ matrix with $n\ge1$, $b\in\mathbb R^n$ with $b\ne0$, and $m\ge0$ an integer. The $m$-th MINRES iterate $x_m$ from $x_0=0$ is the $m$-th [GMRES iterate](is-gmresiterate.md) for $Ax=b$: it minimizes $\|b-Ax\|_2$ over the [Krylov subspace](../conjugate-gradient-method/krylov.md) $\mathcal K_m(A,b)$, with $\mathcal K_0(A,b)=\{0\}$. With [spectral condition number](../conjugate-gradient-method/cond-num.md) $\kappa=\lambda_{\max}/\lambda_{\min}$,

$$\frac{\|b-Ax_m\|_2}{\|b\|_2}\le 2\left(\frac{\sqrt\kappa-1}{\sqrt\kappa+1}\right)^m,$$

where a zeroth power is $1$ even if its base is $0$.

## Depends on

- [GMRES iterate](is-gmresiterate.md)
- [Krylov subspace](../conjugate-gradient-method/krylov.md)
- [Spectral condition number of a positive definite matrix](../conjugate-gradient-method/cond-num.md)

## Proof depends on

- [The GMRES polynomial bound](rss-le-of-is-gmresiterate.md)
- [Polynomial action bound for symmetric matrices](polynomial-action-bound-for-symmetric-matrices.md)
- [Normalized Chebyshev bound on a positive interval](../../../Analysis/approximation-theory/minimax-property-of-the-chebyshev-polynomials/normalized-chebyshev-bound-on-a-positive-interval.md)

## Expansion

For $\lambda_{\min}<\lambda_{\max}$, apply the normalized Chebyshev bound to this interval, use the symmetric-matrix estimate for $\|p(A)b\|_2$, and compare with the minimizing residual. For $m=0$, the residual is $b$. If $\kappa=1$ and $m\ge1$, the eigenvalues all coincide, so $A=\lambda_{\min}I$; $b/\lambda_{\min}$ belongs to $\mathcal K_m(A,b)$ and has residual zero. This case does not require an interval of positive width.

## Related topics

- [The conjugate gradient error bound in terms of the condition number](../conjugate-gradient-method/energy-norm-iterate-sub-le-cond-num.md): the energy norm of the error rather than the Euclidean residual.
- [GMRES residual bound for diagonalizable matrices](gmres-residual-bound-for-diagonalizable-matrices.md): the more general spectral estimate, with a factor from the eigenvector change of basis.

## Sources

- T. A. Driscoll and R. J. Braun, [*Fundamentals of Numerical Computation*](https://fncbook.com/minrescg), §8.6.2 for the MINRES minimization problem and Theorem 8.6.2, (8.6.10), for the definite-case residual bound. [Fixed version of the theorem](https://github.com/fncbook/fnc/blob/2964eedb1f5098eb69c553a77d2c044615618abc/chapter8/minrescg.md#L150-L160).
- R. Barrett et al., [*Templates for the Solution of Linear Systems*](https://www.netlib.org/templates/templates.pdf), 2nd ed., SIAM, 1994, §2.3.2 for MINRES and SYMMLQ.
