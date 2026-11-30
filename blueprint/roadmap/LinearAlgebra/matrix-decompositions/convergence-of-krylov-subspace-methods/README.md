# Convergence of Krylov subspace methods

Bounds on how fast Krylov subspace methods converge, all of the form "the error or residual after $m$ steps is at most the size of the best polynomial $p$ of degree $m$ with $p(0) = 1$ on the spectrum, times a constant". For a diagonalizable matrix the constant in the GMRES bound is the condition number of the eigenvector matrix; for a symmetric positive definite matrix MINRES and conjugate gradients both converge at the rate $(\sqrt\kappa - 1)/(\sqrt\kappa + 1)$; and preconditioning by a positive definite $M$ replaces $\kappa(A)$ by the eigenvalue ratio of $M^{-1}A$.

- [GMRES residual bound for diagonalizable matrices](gmres-residual-bound-for-diagonalizable-matrices.md)
- [Convergence of MINRES for positive definite matrices](convergence-of-minres-for-positive-definite-matrices.md)
- [Convergence of preconditioned conjugate gradients](convergence-of-preconditioned-conjugate-gradients.md)

## Related topics

- [Conjugate gradient method](../conjugate-gradient-method/README.md)
- [GMRES](../gmres/README.md)
- [Arnoldi and Lanczos iterations](../arnoldi-and-lanczos-iterations/README.md)
- [Projection methods for linear systems](../../../Analysis/numerical-analysis/stationary-iterative-methods/projection-methods-for-linear-systems/README.md): steepest descent and minimal residual iteration, the one-dimensional projection methods.
- [Minimax property of the Chebyshev polynomials](../../../Analysis/approximation-theory/minimax-property-of-the-chebyshev-polynomials/README.md)
