# Strongly convex nonsmooth interpolation conditions

For $\mu > 0$ and $L = \infty$, a finite set $\{(x_i, g_i, f_i)\}_{i \in I}$ is $\mathcal{F}_{\mu, \infty}(H)$-interpolable if and only if $f_i - f_j - \langle g_j, x_i - x_j \rangle \ge \frac{\mu}{2}\|x_i - x_j\|^2$ for all $i, j \in I$.

Let $H$ be a real Hilbert space, let $\mu > 0$, and let $I$ be a finite nonempty index set. A finite set $\{(x_i, g_i, f_i)\}_{i \in I} \subset H \times H \times \mathbb{R}$ is $\mathcal{F}_{\mu, \infty}(H)$-interpolable if and only if for all $i, j \in I$,

$$
f_i - f_j - \langle g_j, x_i - x_j \rangle - \frac{\mu}{2}\|x_i - x_j\|^2 \ge 0.
$$

This condition is the $L \to \infty$ limit of the Taylor–Hendrickx–Glineur $\mathcal{F}_{\mu, L}$ inequality. Its proof reduces directly to piecewise-linear convex interpolation by the quadratic shift $\tilde{f}_i := f_i - \frac{\mu}{2}\|x_i\|^2$ and $\tilde{g}_i := g_i - \mu x_i$: the hypothesis is algebraically identical to $\tilde{f}_i - \tilde{f}_j - \langle \tilde{g}_j, x_i - x_j \rangle \ge 0$ for all $i, j \in I$. Taking $\underline{\phi}(x) = \max_{j \in I}(\tilde{f}_j + \langle \tilde{g}_j, x - x_j \rangle) \in \mathcal{F}_{0, \infty}(H)$ and setting $f(x) := \underline{\phi}(x) + \frac{\mu}{2}\|x\|^2$ gives an explicit $\mu$-strongly convex interpolant in $\mathcal{F}_{\mu, \infty}(H)$ with $f(x_i) = f_i$ and $g_i \in \partial f(x_i)$ for all $i \in I$.

## Depends on

- [The class of smooth strongly convex functions](smooth-strongly-convex-function-class.md)
- [Exact interpolability by a function class](function-class-interpolability.md)
- [Convex interpolability via piecewise-linear extension](convex-interpolability-via-piecewise-linear-extension.md)

## Proof depends on

- [Convex interpolability via piecewise-linear extension](convex-interpolability-via-piecewise-linear-extension.md)
- [First-order condition for strong convexity](../../gradient-descent/add-inner-add-le-of-strong-convex-on.md)

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Exact worst-case performance of first-order methods for composite convex optimization," *SIAM Journal on Optimization* 27(3):1283–1313, 2017, Theorem 3.1 (case $L = \infty$), [doi:10.1137/16M108104X](https://doi.org/10.1137/16M108104X).
