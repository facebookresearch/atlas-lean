# Tikhonov SVD filtering for finite tomographic inverse problems

Applying quadratic Tikhonov regularization with parameter $\alpha > 0$ to any finite-dimensional linear tomographic operator $A$ produces a unique well-conditioned solution whose singular-value filter factors damp null-space and small-singular-value modes.

**Theorem.** Let $A \in \mathbb{R}^{m \times n}$ ($m, n \ge 1$) be a finite tomographic forward matrix with singular value decomposition $A = \sum_{i=1}^r \sigma_i u_i v_i^\mathsf{T}$ ($r = \operatorname{rank}(A)$, singular values $\sigma_1 \ge \dots \ge \sigma_r > 0$), let $y \in \mathbb{R}^m$, and let $\alpha > 0$. Consider the [Tikhonov functional](../../../Analysis/convex-analysis-and-variations/tikhonov-regularization/tikhonov-functional.md) $J_\alpha(x) = \|A x - y\|_2^2 + \alpha \|x\|_2^2$.

**1. (Unique filtered solution.)** $J_\alpha$ has a unique global minimizer $x_\alpha = (A^\mathsf{T} A + \alpha I_n)^{-1} A^\mathsf{T} y$, given in the singular basis by

$$x_\alpha = \sum_{i=1}^r \frac{\sigma_i}{\sigma_i^2 + \alpha}\,\langle u_i, y \rangle\,v_i.$$

**2. (Spectral damping and conditioning.)** Every component in $\ker(A)$ vanishes in $x_\alpha$, the filter factors $\phi_i(\alpha) = \sigma_i^2 / (\sigma_i^2 + \alpha)$ lie in $(0, 1)$, and the normal-equation operator $A^\mathsf{T} A + \alpha I_n$ is symmetric positive definite with Euclidean condition number

$$\kappa_2(A^\mathsf{T} A + \alpha I_n) = \frac{\sigma_{\max}^2 + \alpha}{\sigma_{\min}^2 + \alpha} \le 1 + \frac{\|A\|_2^2}{\alpha},$$

where $\sigma_{\max} = \|A\|_2$ and $\sigma_{\min} = 0$ whenever $r < n$.

**3. (Zero-regularization limit.)** As $\alpha \to 0^+$, $x_\alpha$ converges to the minimum-norm least-squares solution $A^+ y = \sum_{i=1}^r \sigma_i^{-1} \langle u_i, y \rangle v_i$.

**Proof sketch.** Existence and uniqueness of the minimizer solving the normal equations $(A^\mathsf{T} A + \alpha I_n) x_\alpha = A^\mathsf{T} y$ follow directly from [existence and uniqueness of the Tikhonov minimizer](../../../Analysis/convex-analysis-and-variations/tikhonov-regularization/exists-unique-tikhonov-minimizer.md) and [Tikhonov normal equations](../../../Analysis/convex-analysis-and-variations/tikhonov-regularization/exists-tikhonov-normal-equations.md) on the real Hilbert spaces $\mathbb{R}^n, \mathbb{R}^m$. Extending $v_1, \dots, v_r$ to an orthonormal eigenbasis of $A^\mathsf{T} A$ with eigenvalues $\sigma_1^2, \dots, \sigma_r^2, 0, \dots, 0$ diagonalizes $A^\mathsf{T} A + \alpha I_n$ with eigenvalues $\sigma_i^2 + \alpha \ge \alpha > 0$, yielding the explicit SVD expansion (1), the condition-number ratio (2), and termwise convergence $\sigma_i / (\sigma_i^2 + \alpha) \to \sigma_i^{-1}$ as $\alpha \to 0^+$ (3).

## Depends on

- [Tikhonov functional](../../../Analysis/convex-analysis-and-variations/tikhonov-regularization/tikhonov-functional.md)
- [Finite CT design linearity](../finite-ct-design-agreement/ct-design-apply.md)

## Proof depends on

- [Existence and uniqueness of the Tikhonov minimizer](../../../Analysis/convex-analysis-and-variations/tikhonov-regularization/exists-unique-tikhonov-minimizer.md)
- [Tikhonov normal equations](../../../Analysis/convex-analysis-and-variations/tikhonov-regularization/exists-tikhonov-normal-equations.md)

## Sources

- P. C. Hansen, *Discrete Inverse Problems: Insight and Algorithms*, SIAM (2010), Chapter 4 (Tikhonov regularization, SVD filter factors $\sigma_i^2 / (\sigma_i^2 + \alpha)$, and conditioning), <https://doi.org/10.1137/1.9780898718836>.
- H. W. Engl, M. Hanke, and A. Neubauer, *Regularization of Inverse Problems*, Kluwer / Springer (1996), Chapter 5 (Tikhonov filter factors and convergence to $A^+ y$), <https://doi.org/10.1007/978-94-009-1740-8>.
