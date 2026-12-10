# Exact distance contraction rate of fixed-step gradient descent

For fixed-step gradient descent $x_{k+1} = x_k - h \nabla f(x_k)$ with $0 < h < 2/L$ on $f \in \mathcal{F}_{\mu, L}(H)$ ($0 < \mu < L < \infty$), the exact worst-case $N$-step distance contraction factor is $\max(|1 - hL|, |1 - h\mu|)^N$, minimized at $h^\star = \frac{2}{L + \mu}$ with factor $\frac{L - \mu}{L + \mu}$.

Let $H$ be a real Hilbert space, let $0 < \mu < L < \infty$, let $0 < h < 2/L$, and let $\rho(h) := \max(|1 - hL|, |1 - h\mu|) \in (0, 1)$. For every $f \in \mathcal{F}_{\mu, L}(H)$ with unique minimizer $x_\star$ ($\nabla f(x_\star) = 0$) and every $x_0 \in H$, the iterates $x_{k+1} = x_k - h \nabla f(x_k)$ satisfy

$$
\|x_N - x_\star\| \le \rho(h)^N \|x_0 - x_\star\| \qquad \forall N \ge 0.
$$

Moreover, when $H \neq \{0\}$, this rate is **exact**: for $0 < h \le \frac{2}{L + \mu}$ (where $\rho(h) = 1 - h\mu$), equality is attained by $f(x) = \frac{\mu}{2}\|x\|^2$, and for $\frac{2}{L + \mu} \le h < \frac{2}{L}$ (where $\rho(h) = hL - 1$), equality is attained by $f(x) = \frac{L}{2}\|x\|^2$. Choosing $h^\star = \frac{2}{L + \mu}$ yields the optimal contraction factor $\rho(h^\star) = \frac{L - \mu}{L + \mu} = \frac{\kappa - 1}{\kappa + 1}$ ($\kappa = L/\mu$).

Proof for one step (from $d_0 := x_0 - x_\star$ and $g_0 := \nabla f(x_0)$): shifted cocoercivity gives $C := (L + \mu)\langle g_0, d_0 \rangle - L\mu\|d_0\|^2 - \|g_0\|^2 \ge 0$, strong monotonicity gives $\langle g_0, d_0 \rangle - \mu\|d_0\|^2 \ge 0$, and $L$-smoothness gives $L\|d_0\|^2 - \langle g_0, d_0 \rangle \ge 0$. When $h \le \frac{2}{L+\mu}$,

$$
(1 - h\mu)^2\|d_0\|^2 - \|d_0 - h g_0\|^2 = h^2 C + h\bigl(2 - h(L + \mu)\bigr)\bigl(\langle g_0, d_0 \rangle - \mu\|d_0\|^2\bigr) \ge 0;
$$

when $\frac{2}{L+\mu} \le h < \frac{2}{L}$,

$$
(hL - 1)^2\|d_0\|^2 - \|d_0 - h g_0\|^2 = h^2 C + h\bigl(h(L + \mu) - 2\bigr)\bigl(L\|d_0\|^2 - \langle g_0, d_0 \rangle\bigr) \ge 0.
$$

Induction on $N$ yields the $N$-step bound.

## Depends on

- [Taylor–Hendrickx–Glineur interpolation theorem for smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-interpolation-conditions.md)
- [Linear convergence of gradient descent for strongly convex functions](../../gradient-descent/gradient-descent-strongly-convex-linear.md)

## Proof depends on

- [Taylor–Hendrickx–Glineur interpolation theorem for smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-interpolation-conditions.md)
- [Exact interpolation conditions for cocoercive and strongly monotone operators](../function-and-operator-interpolation/cocoercive-and-strongly-monotone-operator-interpolation.md)

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Section 4.1, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
- Y. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer, 2018, Theorem 2.1.15.
