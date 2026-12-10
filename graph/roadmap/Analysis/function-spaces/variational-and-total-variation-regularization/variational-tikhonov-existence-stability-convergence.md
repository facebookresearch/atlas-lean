# Existence, stability, and convergence of Banach-space variational regularization

When the sublevel sets of the variational Tikhonov functional $J_\alpha$ are sequentially $\tau_X$-compact, global minimizers exist, depend $\tau_X$-stably on the data, and converge along subsequences to $\mathcal{R}$-minimizing solutions as $\delta \to 0^+$ with $\alpha(\delta) \to 0$ and $\delta^p / \alpha(\delta) \to 0$.

**Theorem.** Under the standing assumptions of [Banach-space variational regularization](variational-tikhonov-regularization-banach.md) ($1 \le p < \infty$, $\alpha > 0$), assume in addition that for every $M \ge 0$ and every $y \in Y$, the sublevel set $\{x \in X : J_\alpha(x; y) \le M\}$ is sequentially $\tau_X$-compact (for instance, when $X$ is reflexive with weak topology $\tau_X$ and $\mathcal{R}$ is norm-coercive, or $X$ is the dual of a separable Banach space with weak-$*$ topology and norm-bounded sublevel sets).

1. **Existence:** For every $y^\delta \in Y$ and $\alpha > 0$, $J_\alpha(\cdot; y^\delta)$ attains a global minimum on $\mathcal{D}(\mathcal{R})$.
2. **Stability:** If $y_n \to y^\delta$ in $Y$ and $x_n \in \arg\min_{x \in X} J_\alpha(x; y_n)$, then $(x_n)$ has a $\tau_X$-convergent subsequence, and every $\tau_X$-cluster point $x^*$ minimizes $J_\alpha(\cdot; y^\delta)$ and satisfies $\mathcal{R}(x_{n_k}) \to \mathcal{R}(x^*)$ along the converging subsequence.
3. **Convergence:** Suppose $A x = y^\dagger$ admits an $\mathcal{R}$-minimizing solution, $\|y_n - y^\dagger\|_Y \le \delta_n \to 0^+$, and $\alpha_n > 0$ satisfies $\alpha_n \to 0^+$ and $\delta_n^p / \alpha_n \to 0$. Then every sequence $x_n \in \arg\min_x J_{\alpha_n}(x; y_n)$ has a $\tau_X$-convergent subsequence; every cluster point is an $\mathcal{R}$-minimizing solution $x^\dagger$, with $\mathcal{R}(x_{n_k}) \to \mathcal{R}(x^\dagger)$.

**Proof sketch.** Direct method of the calculus of variations gives (1) from $\tau_X$-sequential compactness and lower semicontinuity of $\|A(\cdot) - y^\delta\|_Y^p$ and $\mathcal{R}$. For (2) and (3), comparing $J_{\alpha_n}(x_n; y_n) \le J_{\alpha_n}(x^\dagger; y_n) \le \frac{1}{p}\delta_n^p + \alpha_n \mathcal{R}(x^\dagger)$ yields $\limsup_{n \to \infty} \mathcal{R}(x_n) \le \mathcal{R}(x^\dagger)$ and $\|A x_n - y_n\|_Y \to 0$; passing to a $\tau_X$-convergent subsequence and using sequential lower semicontinuity identifies the limit as an $\mathcal{R}$-minimizing solution.

## Depends on

- [Convex variational Tikhonov regularization in Banach spaces](variational-tikhonov-regularization-banach.md)

## Proof depends on

- [Convex variational Tikhonov regularization in Banach spaces](variational-tikhonov-regularization-banach.md)

## Sources

- B. Hofmann, B. Kaltenbacher, C. Pöschl, and O. Scherzer, [*A convergence rates result for Tikhonov regularization in Banach spaces with non-smooth operators*](https://doi.org/10.1088/0266-5611/23/3/009), Inverse Problems 23(3) (2007), 987–1010: Section 3.1.
- O. Scherzer, M. Grasmair, H. Grossauer, M. Haltmeier, and F. Lenzen, [*Variational Methods in Imaging*](https://doi.org/10.1007/978-0-387-69277-7), Springer, 2009: Section 3.2.
