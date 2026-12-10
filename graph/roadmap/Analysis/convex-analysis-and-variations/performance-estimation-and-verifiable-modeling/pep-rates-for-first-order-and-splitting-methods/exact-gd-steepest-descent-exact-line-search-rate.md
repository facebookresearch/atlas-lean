# Exact PEP convergence rate of gradient descent with exact line search

Gradient descent with exact line search on any $\mu$-strongly convex $L$-smooth function $f \in \mathcal{F}_{\mu, L}(H)$ ($0 < \mu < L < \infty$) satisfies the exact worst-case bound $f(x_N) - f(x_\star) \le \left(\frac{L - \mu}{L + \mu}\right)^{2N}(f(x_0) - f(x_\star))$, extending Kantorovich's quadratic rate to all smooth strongly convex functions.

Let $H$ be a real Hilbert space, let $0 < \mu < L < \infty$, and let $f \in \mathcal{F}_{\mu, L}(H)$ have unique minimizer $x_\star$. Consider steepest descent with exact line search:

$$
\gamma_k := \operatorname*{argmin}_{\gamma \in \mathbb{R}} f\bigl(x_k - \gamma \nabla f(x_k)\bigr), \qquad x_{k+1} := x_k - \gamma_k \nabla f(x_k) \qquad (k \ge 0).
$$

Note that exact line search enforces the orthogonality condition $\langle \nabla f(x_{k+1}), \nabla f(x_k) \rangle = 0$ and $\langle \nabla f(x_{k+1}), x_{k+1} - x_k \rangle = 0$. Then for every $N \ge 0$,

$$
f(x_N) - f(x_\star) \le \left(\frac{L - \mu}{L + \mu}\right)^{2N} \bigl(f(x_0) - f(x_\star)\bigr),
$$

and when $\dim H \ge 2$, equality is attained for every $N$ on the two-dimensional convex quadratic $f(u, v) = \frac{\mu}{2}u^2 + \frac{L}{2}v^2$ starting at $(u_0, v_0) = (L, \mu)$. Proof by PEP duality: imposing $\langle g_1, g_0 \rangle = 0$ and $\langle g_1, x_1 - x_0 \rangle = 0$ alongside the $\mathcal{F}_{\mu, L}$ interpolation inequalities on $\{x_0, x_1, x_\star\}$ admits an explicit closed-form dual certificate proving the one-step contraction factor $\left(\frac{L - \mu}{L + \mu}\right)^2$ without requiring knowledge of $\mu$ or $L$ in the algorithm.

## Depends on

- [Taylor–Hendrickx–Glineur interpolation theorem for smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-interpolation-conditions.md)
- [Dual PEP feasibility yields a finite sum-of-squares proof certificate](../performance-estimation-semidefinite-framework/dual-pep-weak-duality-and-sos-proof-certificate.md)

## Proof depends on

- [Taylor–Hendrickx–Glineur interpolation theorem for smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-interpolation-conditions.md)
- [Dual PEP feasibility yields a finite sum-of-squares proof certificate](../performance-estimation-semidefinite-framework/dual-pep-weak-duality-and-sos-proof-certificate.md)

## Sources

- E. de Klerk, F. Glineur, and A. B. Taylor, "On the worst-case complexity of the gradient method with exact line search for smooth strongly convex functions," *Optimization Letters* 11(7):1185–1199, 2017, Theorem 1.2, [doi:10.1007/s11590-016-1087-4](https://doi.org/10.1007/s11590-016-1087-4).
