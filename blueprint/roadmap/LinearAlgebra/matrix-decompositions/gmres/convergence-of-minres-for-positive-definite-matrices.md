# Convergence of MINRES for positive definite matrices

Let $n \ge 1$, let $A$ be a real symmetric positive definite $n \times n$ matrix with [spectral condition number](../conjugate-gradient-method/cond-num.md) $\kappa = \lambda_{\max}/\lambda_{\min}$, let $b \in \mathbb{R}^n$ and $m \in \mathbb{N}$. The $m$-th MINRES iterate $x_m$ is the vector of the Krylov space $\mathcal{K}_m(A, b)$ that minimizes $\|b - Ax\|_2$ there, that is, the $m$-th [GMRES iterate](is-gmresiterate.md) from $x_0 = 0$ (MINRES computes it with the short Lanczos recurrence available for symmetric $A$). Then

$$\frac{\|b - A x_m\|_2}{\|b\|_2} \le 2 \left(\frac{\sqrt{\kappa} - 1}{\sqrt{\kappa} + 1}\right)^m \qquad (b \ne 0).$$

This is the same factor as in the [conjugate gradient error bound](../conjugate-gradient-method/energy-norm-iterate-sub-le-cond-num.md); the two methods differ in what they minimize over $\mathcal{K}_m(A, b)$, the residual in the $2$-norm for MINRES and the error in the energy norm for conjugate gradients.

Proof: the residual of $x_m$ is at most $\|p(A) b\|_2$ for every real polynomial $p$ of degree at most $m$ with $p(0) = 1$. Since $A$ is symmetric, $\|p(A) b\|_2 \le \max_i |p(\lambda_i)|\, \|b\|_2$. Take $p(\lambda) = T_m\bigl(\tfrac{\lambda_{\max} + \lambda_{\min} - 2\lambda}{\lambda_{\max} - \lambda_{\min}}\bigr) / T_m\bigl(\tfrac{\lambda_{\max} + \lambda_{\min}}{\lambda_{\max} - \lambda_{\min}}\bigr)$ with $T_m$ the Chebyshev polynomial; its maximum on $[\lambda_{\min}, \lambda_{\max}]$ is $2\rho^m/(1 + \rho^{2m}) \le 2\rho^m$ with $\rho = (\sqrt\kappa - 1)/(\sqrt\kappa + 1)$. (When $\kappa = 1$, $A$ is a multiple of the identity and $x_1$ already solves the system.)

## Depends on

- [GMRES iterate](is-gmresiterate.md)
- [Krylov subspace](../conjugate-gradient-method/krylov.md)
- [Spectral condition number of a positive definite matrix](../conjugate-gradient-method/cond-num.md)

## Proof depends on

- [The GMRES polynomial bound](rss-le-of-is-gmresiterate.md)

## Expansion

The Chebyshev estimate used in the proof, $\min_{p(0) = 1} \max_{[a, c]} |p| \le 2\bigl((\sqrt{c/a} - 1)/(\sqrt{c/a} + 1)\bigr)^m$ for $0 < a < c$ over real polynomials of degree at most $m$, is proved inside [the Chebyshev bound for Krylov energy minimizers](../conjugate-gradient-method/energy-norm-le-of-is-min-krylov.md) but is not a page of its own. A good expansion states it as a page beside the [minimax property of the Chebyshev polynomials](../../../Analysis/approximation-theory/minimax-property-of-the-chebyshev-polynomials/README.md), together with the bound $\|p(A) v\|_2 \le \max_i |p(\lambda_i)| \|v\|_2$ for symmetric $A$, lists both under `## Proof depends on` here and removes `not_ready`.

## Related topics

- [GMRES residual bound for diagonalizable matrices](gmres-residual-bound-for-diagonalizable-matrices.md): the general bound, of which this is the symmetric definite case with $\kappa_2(X) = 1$.
- [Arnoldi and Lanczos iterations](../arnoldi-and-lanczos-iterations/README.md)

## Sources

- T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*, online edition, Section 8.6, MINRES and conjugate gradients: Section 8.6.2 (MINRES minimizes the residual over the Krylov spaces, which Section 8.4 generates from $\mathbf{b}$) and Theorem 8.6.2 (MINRES and CG convergence, definite case), (8.6.10). <https://fncbook.com/minrescg>
- R. Barrett et al., *Templates for the Solution of Linear Systems: Building Blocks for Iterative Methods*, second edition, SIAM, 1994, Section 2.3.2, MINRES and SYMMLQ. <https://www.netlib.org/templates/templates.pdf>
