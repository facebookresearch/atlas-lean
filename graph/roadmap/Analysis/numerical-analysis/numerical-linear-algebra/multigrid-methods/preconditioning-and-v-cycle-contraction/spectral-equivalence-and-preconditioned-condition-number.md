# Spectral equivalence of SPD operators and preconditioned condition number

If a symmetric positive-definite preconditioner $B$ is spectrally equivalent to an SPD matrix $A$ with constants $c_1, c_2$, then the preconditioned operator $B^{-1} A$ has condition number at most $c_2 / c_1$; for a family of discretizations, the PCG bound is mesh independent if $c_2 / c_1$ stays bounded independently of the mesh.

Let $A, B \in \mathbb{R}^{n \times n}$ be symmetric positive definite. Suppose $A$ and $B$ are spectrally equivalent with constants $0 < c_1 \le c_2$, meaning

$$
c_1 \, x^T B x \le x^T A x \le c_2 \, x^T B x \qquad \text{for all } x \in \mathbb{R}^n.
$$

Then:

1. the preconditioned operator $B^{-1} A$ is self-adjoint and positive definite with respect to both the $A$-inner product and the $B$-inner product, and is similar to the symmetric matrix $B^{-1/2} A B^{-1/2}$;
2. every eigenvalue $\lambda$ of $B^{-1} A$ lies in $[c_1, c_2]$, so the spectral condition number satisfies

$$
\kappa(B^{-1} A) = \frac{\lambda_{\max}(B^{-1} A)}{\lambda_{\min}(B^{-1} A)} \le \frac{c_2}{c_1};
$$

3. preconditioned conjugate gradient (PCG) applied to $Ax = b$ with preconditioner $B$ satisfies the energy-error bound

$$
\|x - x_k\|_A \le 2 \Bigl( \frac{\sqrt{c_2 / c_1} - 1}{\sqrt{c_2 / c_1} + 1} \Bigr)^k \|x - x_0\|_A.
$$

## Depends on

- [Convergence of preconditioned conjugate gradients](../../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/conjugate-gradient-method/convergence-of-preconditioned-conjugate-gradients.md)
- [The conjugate gradient error bound in terms of the condition number](../../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/conjugate-gradient-method/energy-norm-iterate-sub-le-cond-num.md)

## Proof depends on

- [Convergence of preconditioned conjugate gradients](../../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/conjugate-gradient-method/convergence-of-preconditioned-conjugate-gradients.md)
- [The conjugate gradient error bound in terms of the condition number](../../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/conjugate-gradient-method/energy-norm-iterate-sub-le-cond-num.md)

## Sources

- [A. Toselli and O. Widlund, *Domain Decomposition Methods — Algorithms and Theory*, Springer, 2005](https://doi.org/10.1007/b137868), Appendix C.1, pp. 395–396.
- [Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003](https://doi.org/10.1137/1.9780898718003), Section 9.2, pp. 276–278.
