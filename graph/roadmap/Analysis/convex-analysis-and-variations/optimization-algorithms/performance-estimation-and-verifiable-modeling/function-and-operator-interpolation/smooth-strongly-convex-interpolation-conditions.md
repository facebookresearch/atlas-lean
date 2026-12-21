# Taylor–Hendrickx–Glineur interpolation theorem for smooth strongly convex functions

For $0 \le \mu < L < \infty$, a finite set $\{(x_i, g_i, f_i)\}_{i \in I}$ is $\mathcal{F}_{\mu, L}(H)$-interpolable if and only if every ordered pair $(i, j)$ satisfies the exact quadratic inequality linking values, gradients, and iterates.

Let $H$ be a real Hilbert space, let $0 \le \mu < L < \infty$ (so $1 - \mu/L > 0$), and let $I$ be a finite nonempty index set. A finite set $\{(x_i, g_i, f_i)\}_{i \in I} \subset H \times H \times \mathbb{R}$ is $\mathcal{F}_{\mu, L}(H)$-interpolable if and only if for all $i, j \in I$,

$$
f_i - f_j - \langle g_j, x_i - x_j \rangle \ge \frac{1}{2(1 - \mu/L)}\!\left(\frac{1}{L}\|g_i - g_j\|^2 + \mu\|x_i - x_j\|^2 - \frac{2\mu}{L}\langle g_j - g_i, x_j - x_i \rangle\right).
$$

When $\mu = 0$, this reduces directly to the $\mathcal{F}_{0, L}(H)$ condition $f_i - f_j - \langle g_j, x_i - x_j \rangle \ge \frac{1}{2L}\|g_i - g_j\|^2$. In the general case $0 < \mu < L$, define shifted triples $\tilde{f}_i := f_i - \frac{\mu}{2}\|x_i\|^2$ and $\tilde{g}_i := g_i - \mu x_i$. Because $f \in \mathcal{F}_{\mu, L}(H)$ if and only if $\phi(x) := f(x) - \frac{\mu}{2}\|x\|^2$ belongs to $\mathcal{F}_{0, L - \mu}(H)$, the original data are $\mathcal{F}_{\mu, L}(H)$-interpolable if and only if $\{(x_i, \tilde{g}_i, \tilde{f}_i)\}_{i \in I}$ is $\mathcal{F}_{0, L - \mu}(H)$-interpolable. Expanding $\tilde{f}_i - \tilde{f}_j - \langle \tilde{g}_j, x_i - x_j \rangle \ge \frac{1}{2(L - \mu)}\|\tilde{g}_i - \tilde{g}_j\|^2$ reproduces the displayed inequality identically. Summing the $(i, j)$ and $(j, i)$ inequalities eliminates $f_i, f_j$ and recovers $\langle g_i - g_j - \mu(x_i - x_j),\, L(x_i - x_j) - (g_i - g_j) \rangle \ge 0$.

## Depends on

- [The class of smooth strongly convex functions](smooth-strongly-convex-function-class.md)
- [Exact interpolability by a function class](function-class-interpolability.md)
- [Smooth convex interpolation conditions](smooth-convex-interpolation-conditions.md)

## Proof depends on

- [The class of smooth strongly convex functions](smooth-strongly-convex-function-class.md)
- [Smooth convex interpolation conditions](smooth-convex-interpolation-conditions.md)

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Theorem 4, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Exact worst-case performance of first-order methods for composite convex optimization," *SIAM Journal on Optimization* 27(3):1283–1313, 2017, Theorem 3.1, [doi:10.1137/16M108104X](https://doi.org/10.1137/16M108104X).
