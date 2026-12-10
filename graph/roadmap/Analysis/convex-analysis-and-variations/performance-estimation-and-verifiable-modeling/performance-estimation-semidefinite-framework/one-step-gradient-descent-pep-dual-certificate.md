# Dual sum-of-squares certificate for one-step gradient descent

For one step of gradient descent $x_1 = x_0 - \frac{1}{L}g_0$ on $f \in \mathcal{F}_{0, L}(H)$ ($L > 0$), summing the three exact interpolation inequalities for ordered pairs $(0, 1)$, $(\star, 0)$, and $(\star, 1)$ with equal multipliers $\frac{1}{2}$ yields an exact sum-of-squares identity certifying $f(x_1) - f(x_\star) \le \frac{L}{6}\|x_0 - x_\star\|^2$.

Let $H$ be a real Hilbert space, let $L > 0$, let $f \in \mathcal{F}_{0, L}(H)$ have a global minimizer $x_\star \in H$ (so $g_\star = \nabla f(x_\star) = 0$), and let $x_0 \in H$ with $g_0 = \nabla f(x_0)$, $x_1 = x_0 - \frac{1}{L}g_0$, and $g_1 = \nabla f(x_1)$. Under the convention $Q_{i, j} := f(x_i) - f(x_j) - \langle g_j, x_i - x_j \rangle - \frac{1}{2L}\|g_i - g_j\|^2 \ge 0$ (evaluation at $i$, tangent at $j$; written $(j, i) = (1, 0), (0, \star), (1, \star)$ when indexed tangent-first), the three active smooth convex interpolation residuals are

$$
Q_{0, 1} := f(x_0) - f(x_1) - \langle g_1, x_0 - x_1 \rangle - \frac{1}{2L}\|g_0 - g_1\|^2 \ge 0,
$$

$$
Q_{\star, 0} := f(x_\star) - f(x_0) - \langle g_0, x_\star - x_0 \rangle - \frac{1}{2L}\|g_0\|^2 \ge 0,
$$

$$
Q_{\star, 1} := f(x_\star) - f(x_1) - \langle g_1, x_\star - x_1 \rangle - \frac{1}{2L}\|g_1\|^2 \ge 0.
$$

Then with equal dual multipliers $\lambda_{0, 1} = \lambda_{\star, 0} = \lambda_{\star, 1} = \frac{1}{2}$, the following exact algebraic sum-of-squares identity holds for all $x_0, x_\star, g_0, g_1 \in H$ and $f(x_0), f(x_1), f(x_\star) \in \mathbb{R}$:

$$
\frac{L}{6}\|x_0 - x_\star\|^2 - \bigl(f(x_1) - f(x_\star)\bigr) = \frac{1}{2}\bigl(Q_{0, 1} + Q_{\star, 0} + Q_{\star, 1}\bigr) + \frac{L}{6}\left\|(x_0 - x_\star) - \frac{3}{2L}(g_0 + g_1)\right\|^2 + \frac{1}{8L}\|g_0 - g_1\|^2.
$$

Because $Q_{0, 1}, Q_{\star, 0}, Q_{\star, 1} \ge 0$, every term on the right-hand side is nonnegative, certifying

$$
f(x_1) - f(x_\star) \le \frac{L}{6}\|x_0 - x_\star\|^2.
$$

In the Gram basis $P = [x_0 - x_\star, g_0, g_1]$, the dual slack matrix of the quadratic remainder is the rank-$2$ positive semidefinite matrix

$$
S = \begin{pmatrix} \frac{L}{6} & -\frac{1}{4} & -\frac{1}{4} \\ -\frac{1}{4} & \frac{1}{2L} & \frac{1}{4L} \\ -\frac{1}{4} & \frac{1}{4L} & \frac{1}{2L} \end{pmatrix} \succeq 0.
$$

Proof: substitute $x_0 - x_1 = \frac{1}{L}g_0$ and $x_1 - x_\star = (x_0 - x_\star) - \frac{1}{L}g_0$ into $\frac{1}{2}(Q_{0, 1} + Q_{\star, 0} + Q_{\star, 1})$: the $f(x_0)$ terms cancel, the remaining function-value terms combine to $f(x_\star) - f(x_1)$, and collecting inner products in $(x_0 - x_\star, g_0, g_1)$ matches $\frac{L}{6}\|(x_0 - x_\star) - \frac{3}{2L}(g_0 + g_1)\|^2 + \frac{1}{8L}\|g_0 - g_1\|^2$ coefficient by coefficient.

## Depends on

- [Smooth convex interpolation conditions](../function-and-operator-interpolation/smooth-convex-interpolation-conditions.md)
- [Dual PEP feasibility yields a finite sum-of-squares proof certificate](dual-pep-weak-duality-and-sos-proof-certificate.md)

## Proof depends on

- [Smooth convex interpolation conditions](../function-and-operator-interpolation/smooth-convex-interpolation-conditions.md)
- [Dual PEP feasibility yields a finite sum-of-squares proof certificate](dual-pep-weak-duality-and-sos-proof-certificate.md)

## Sources

- Y. Drori and M. Teboulle, "Performance of first-order methods for smooth convex minimization: a novel approach," *Mathematical Programming* 145(1–2):451–482, 2014, Section 3.2 and Theorem 3.1 (case $N = 1$, unit normalized step $h = 1$, i.e. physical step $1/L$), [doi:10.1007/s10107-013-0653-0](https://doi.org/10.1007/s10107-013-0653-0).
- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Section 4.1, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
