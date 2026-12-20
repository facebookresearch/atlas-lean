# Bregman iteration for convex variational inverse problems

Bregman iteration repeatedly replaces the penalty $\mathcal{R}$ by its Bregman distance at the previous iterate, producing monotonically decreasing data residuals and monotonically decreasing Bregman errors to the exact solution prior to Morozov discrepancy stopping.

**Theorem (Osher–Burger–Goldfarb–Xu–Yin, 2005; Burger–Resmerita–He, 2007).** Under the standing assumptions of [Banach-space variational regularization](variational-tikhonov-regularization-banach.md) with $Y$ a real Hilbert space, $p = 2$, and $\tau_X$-sequentially compact sublevel sets of $J_\alpha$, fix $\alpha > 0$, choose an initial minimizer $u_0 \in \arg\min_{u \in X} \mathcal{R}(u)$ (so that $p_0 := 0 \in \partial \mathcal{R}(u_0)$), and let $y^\delta \in Y$ satisfy $\|y^\delta - A x^\dagger\|_Y \le \delta$ for an exact solution $x^\dagger \in \mathcal{D}(\mathcal{R})$. Define the **Bregman iterates** recursively for $k = 0, 1, 2, \dots$ by

$$
u_{k+1} \in \arg\min_{u \in X} \left\{ \frac{1}{2}\|A u - y^\delta\|_Y^2 + \alpha D_{\mathcal{R}}^{p_k}(u, u_k) \right\}, \qquad p_{k+1} := p_k - \frac{1}{\alpha} A^*(A u_{k+1} - y^\delta) \in \partial \mathcal{R}(u_{k+1}).
$$

1. **Well-definedness and residual descent:** Minimizers $u_{k+1}$ exist at every step, $p_{k+1} \in \partial \mathcal{R}(u_{k+1})$, and the residuals decrease monotonically: $\|A u_{k+1} - y^\delta\|_Y \le \|A u_k - y^\delta\|_Y$ with $\lim_{k \to \infty} \|A u_k - y^\delta\|_Y = \inf_{u \in \mathcal{D}(\mathcal{R})} \|A u - y^\delta\|_Y$.
2. **Monotonic Bregman error decrease before stopping:** For every $k \ge 0$ such that $\|A u_{k+1} - y^\delta\|_Y \ge \delta$,

$$
D_{\mathcal{R}}^{p_{k+1}}(x^\dagger, u_{k+1}) + D_{\mathcal{R}}^{p_k}(u_{k+1}, u_k) \le D_{\mathcal{R}}^{p_k}(x^\dagger, u_k).
$$

3. **Discrepancy stopping bound under a range source condition:** If $x^\dagger$ satisfies the range source condition $\xi^\dagger = A^* w \in \partial \mathcal{R}(x^\dagger)$ and the iteration is stopped at the first index $k(\delta)$ where $\|A u_{k(\delta)} - y^\delta\|_Y \le \tau \delta$ ($\tau > 1$), then the stopped iterate satisfies $D_{\mathcal{R}}^{\xi^\dagger}(u_{k(\delta)}, x^\dagger) = O(\delta)$ as $\delta \to 0^+$.

**Proof sketch.** Fermat's optimality condition for $u_{k+1}$ gives $0 \in A^*(A u_{k+1} - y^\delta) + \alpha(\partial \mathcal{R}(u_{k+1}) - p_k)$, so $p_{k+1} \in \partial \mathcal{R}(u_{k+1})$. Comparing $u_{k+1}$ with $u_k$ gives $\frac{1}{2}\|A u_{k+1} - y^\delta\|^2 + \alpha D_{\mathcal{R}}^{p_k}(u_{k+1}, u_k) \le \frac{1}{2}\|A u_k - y^\delta\|^2$. Applying the three-point identity with $p_{k+1} - p_k = -\alpha^{-1} A^*(A u_{k+1} - y^\delta)$ yields

$$
D_{\mathcal{R}}^{p_{k+1}}(x^\dagger, u_{k+1}) - D_{\mathcal{R}}^{p_k}(x^\dagger, u_k) + D_{\mathcal{R}}^{p_k}(u_{k+1}, u_k) = \frac{1}{\alpha} \langle A u_{k+1} - y^\delta, A x^\dagger - A u_{k+1} \rangle \le \frac{1}{\alpha} \|A u_{k+1} - y^\delta\|_Y \bigl(\delta - \|A u_{k+1} - y^\delta\|_Y\bigr) \le 0
$$

whenever $\|A u_{k+1} - y^\delta\|_Y \ge \delta$. Under $\xi^\dagger = A^* w \in \partial \mathcal{R}(x^\dagger)$, summing the telescopic optimality identities up to $k(\delta)$ yields the $O(\delta)$ stopping rate of Burger–Resmerita–He (2007).

## Depends on

- [Generalized subdifferential Bregman distance](generalized-bregman-distance.md)
- [Elementary properties of generalized Bregman distances](bregman-distance-basic-properties.md)
- [Convex variational Tikhonov regularization in Banach spaces](variational-tikhonov-regularization-banach.md)

## Proof depends on

- [Three-point identity for Bregman divergences](../../convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman-three-point.md)
- [Elementary properties of generalized Bregman distances](bregman-distance-basic-properties.md)
- [Fermat's rule for convex functions](../../convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/fermat-s-rule-for-convex-functions.md)
- [Existence, stability, and convergence of Banach-space variational regularization](variational-tikhonov-existence-stability-convergence.md)

## Sources

- S. Osher, M. Burger, D. Goldfarb, J. Xu, and W. Yin, [*An iterative regularization method for total variation-based image restoration*](https://doi.org/10.1137/040605412), Multiscale Model. Simul. 4(2) (2005), 460–489: Section 3.
- M. Burger, E. Resmerita, and L. He, [*Error estimation for Bregman iterations and inverse scale space methods in image restoration*](https://doi.org/10.1007/s00607-007-0245-z), Computing 81(2–3) (2007), 109–135: Section 3.
