# Convergence of preconditioned conjugate gradients

Let $n \ge 1$, let $A$ and $M$ be real symmetric positive definite $n \times n$ matrices, let $b, x_0 \in \mathbb{R}^n$ and let $x^\star = A^{-1} b$. The preconditioned conjugate gradient method maps a state $(x, r, p)$ with $z = M^{-1} r$ to $(x + \alpha p,\ r',\ z' + \beta p)$, where

$$\alpha = \frac{r^{\mathsf T} z}{p^{\mathsf T} A p}, \qquad r' = r - \alpha A p, \qquad z' = M^{-1} r', \qquad \beta = \frac{r'^{\mathsf T} z'}{r^{\mathsf T} z},$$

starting from $r_0 = b - A x_0$ and $p_0 = M^{-1} r_0$, a quotient with zero denominator being taken to be $0$; let $x_j$ be the first component of its $j$-th state. Write $M = L L^{\mathsf T}$ with $L$ invertible, which is possible because $M$ is congruent to the identity, $Q^{\mathsf T} M Q = I$ with $Q$ invertible, so that $L = (Q^{\mathsf T})^{-1}$ works (the transpose of the [Cholesky factor](../cholesky-factorization/existence-and-uniqueness-of-the-cholesky-factorization.md) of $M$ is another choice), and put $\hat A = L^{-1} A L^{-\mathsf T}$. Then:

1. for every $j$, the vector $L^{\mathsf T} x_j$ is the $j$-th [conjugate gradient iterate](iterate.md) for the system $\hat A u = L^{-1} b$ from $u_0 = L^{\mathsf T} x_0$, so the iterates $x_j$ do not depend on the choice of $L$;
2. the eigenvalues of $M^{-1} A$ are real and positive, and with $\kappa = \lambda_{\max}(M^{-1}A)/\lambda_{\min}(M^{-1}A)$, for every $j$

    $$\|x_j - x^\star\|_A \le 2 \left(\frac{\sqrt{\kappa} - 1}{\sqrt{\kappa} + 1}\right)^j \|x_0 - x^\star\|_A ,$$

    where $\|\cdot\|_A$ is the [energy norm](energy-norm.md).

So a preconditioner helps when $M^{-1}A$ has a much smaller eigenvalue ratio than $A$ while systems with $M$ stay cheap to solve.

Proof: with $\hat p_j = L^{\mathsf T} p_j$ and $\hat r_j = L^{-1} r_j = L^{\mathsf T} z_j$ one has $r_j^{\mathsf T} z_j = \hat r_j^{\mathsf T} \hat r_j$ and $p_j^{\mathsf T} A p_j = \hat p_j^{\mathsf T} \hat A \hat p_j$, so the recurrences become those of the conjugate gradient method for $\hat A$, step by step and with the same zero-denominator cases. Next, $L^{-\mathsf T} \hat A L^{\mathsf T} = M^{-1} A$, so $\hat A$, which is symmetric positive definite, and $M^{-1}A$ have the same eigenvalues. Finally $\|u - \hat u^\star\|_{\hat A} = \|x - x^\star\|_A$ for $u = L^{\mathsf T} x$ and $\hat u^\star = L^{\mathsf T} x^\star$, and the conjugate gradient error bound for $\hat A$ gives the inequality.

## Depends on

- [Conjugate gradient state after $k$ steps](iterate.md)
- [Energy norm induced by a matrix](energy-norm.md)

## Proof depends on

- [Positive-definite matrices are congruent to the identity](../../bilinear-and-quadratic-forms/simultaneous-diagonalization-by-congruence/exists-is-unit-transpose-mul-mul-eq-one.md)
- [The conjugate gradient error bound in terms of the condition number](energy-norm-iterate-sub-le-cond-num.md)
- [Spectral condition number of a positive definite matrix](cond-num.md)

## Related topics

- [Stationary iterative methods](../../../Analysis/numerical-analysis/stationary-iterative-methods/README.md): the Jacobi and SSOR splittings, which also serve as preconditioners.
- [GMRES residual bound for diagonalizable matrices](../gmres/gmres-residual-bound-for-diagonalizable-matrices.md)

## Sources

- Y. Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003, Section 9.2.1, Preserving Symmetry: Algorithm 9.1 (preconditioned conjugate gradient), and, for a Cholesky-type factorization $M = LL^T$, the split system (9.4), Algorithm 9.2 and the proof that the iterates are those of the conjugate gradient method applied to $L^{-1} A L^{-T} u = L^{-1} b$ with $u = L^T x$. <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>
- J. R. Shewchuk, *An Introduction to the Conjugate Gradient Method Without the Agonizing Pain*, edition 1¼, Carnegie Mellon University, 1994, Section 12, Preconditioning: for any (not necessarily unique) matrix $E$ with $EE^T = M$, for instance a Cholesky factor, the matrices $E^{-1}AE^{-T}$ and $M^{-1}A$ have the same eigenvalues; the transformed preconditioned conjugate gradient method applies the conjugate gradient method to $E^{-1}AE^{-T}\hat x = E^{-1}b$, and substituting $\hat x = E^T x$ eliminates $E$ and gives the untransformed method, which is the recurrence above. <https://www.cs.cmu.edu/~quake-papers/painless-conjugate-gradient.pdf>
- R. Barrett et al., *Templates for the Solution of Linear Systems: Building Blocks for Iterative Methods*, second edition, SIAM, 1994, Section 2.3.1, the Preconditioned Conjugate Gradient Method (Figure 2.5) and its convergence bound (2.12) in terms of $\kappa_2(M^{-1}A)$, and Chapter 3, Preconditioners. <https://www.netlib.org/templates/templates.pdf>
