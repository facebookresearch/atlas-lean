# Exact function-value PEP rate of fixed-step gradient descent

For fixed-step gradient descent $x_{k+1} = x_k - h\nabla f(x_k)$ with $0 < h < 2/L$ on $f \in \mathcal{F}_{\mu, L}(H)$ ($0 < \mu < L < \infty$), the exact worst-case $N$-step objective suboptimality satisfies $f(x_N) - f(x_\star) \le \max(|1 - hL|, |1 - h\mu|)^{2N}(f(x_0) - f(x_\star))$, certified by a three-multiplier dual PEP sum-of-squares identity.

Let $H$ be a real Hilbert space, let $0 < \mu < L < \infty$, let $0 < h < 2/L$, and set $\rho := \max(|1 - hL|, |1 - h\mu|) \in (0, 1)$. For every $f \in \mathcal{F}_{\mu, L}(H)$ with unique minimizer $x_\star$ and every $x_0 \in H$, the iterates $x_{k+1} = x_k - h \nabla f(x_k)$ satisfy

$$
f(x_N) - f(x_\star) \le \max\bigl(|1 - hL|,\, |1 - h\mu|\bigr)^{2N} \bigl(f(x_0) - f(x_\star)\bigr) \qquad \forall N \ge 0.
$$

When $H \neq \{0\}$, exact equality is attained by $f(x) = \frac{\mu}{2}\|x\|^2$ for $0 < h \le \frac{2}{L + \mu}$ and by $f(x) = \frac{L}{2}\|x\|^2$ for $\frac{2}{L + \mu} \le h < \frac{2}{L}$, sharpening the classical $(1 - h\mu)^N$ bound to the optimal factor $\bigl(\frac{L - \mu}{L + \mu}\bigr)^{2N}$ at $h^\star = \frac{2}{L + \mu}$.

Proof of the one-step contraction $f(x_1) - f(x_\star) \le \rho^2(f(x_0) - f(x_\star))$: let $Q_{1, 0}, Q_{1, \star}, Q_{0, \star} \ge 0$ denote the $\mathcal{F}_{\mu, L}$ interpolation residuals (with tangent at the first index and evaluation at the second). Assigning nonnegative dual multipliers $\lambda_{1, 0} = \rho$, $\lambda_{1, \star} = 1 - \rho$, and $\lambda_{0, \star} = \rho(1 - \rho)$ cancels all function-value differences identically to $\rho^2(f(x_0) - f(x_\star)) - (f(x_1) - f(x_\star))$, leaving a rank-$2$ positive semidefinite quadratic slack form in $[x_0 - x_\star, g_0, g_1]$ whose leading minors are strictly nonnegative in both regimes $0 < h \le \frac{2}{L + \mu}$ and $\frac{2}{L + \mu} \le h < \frac{2}{L}$. Induction on $N$ completes the proof.

## Depends on

- [Taylor–Hendrickx–Glineur interpolation theorem for smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-interpolation-conditions.md)
- [Dual PEP feasibility yields a finite sum-of-squares proof certificate](../performance-estimation-semidefinite-framework/dual-pep-weak-duality-and-sos-proof-certificate.md)
- [Exact distance contraction rate of fixed-step gradient descent](exact-gd-strongly-convex-distance-contraction.md)

## Proof depends on

- [Taylor–Hendrickx–Glineur interpolation theorem for smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-interpolation-conditions.md)
- [Dual PEP feasibility yields a finite sum-of-squares proof certificate](../performance-estimation-semidefinite-framework/dual-pep-weak-duality-and-sos-proof-certificate.md)

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Exact worst-case convergence rates of the proximal gradient method for composite convex minimization," *Journal of Optimization Theory and Applications* 178(2):455–476, 2018, Theorem 4 (with $g \equiv 0$), [doi:10.1007/s10957-018-1298-1](https://doi.org/10.1007/s10957-018-1298-1).
- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Section 4.1, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
