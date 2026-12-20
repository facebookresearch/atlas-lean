# Convex interpolability via piecewise-linear extension

A finite set of triples $\{(x_i, g_i, f_i)\}_{i \in I}$ in $H \times H \times \mathbb{R}$ is $\mathcal{F}_{0, \infty}(H)$-interpolable if and only if $f_i \ge f_j + \langle g_j, x_i - x_j \rangle$ holds for every pair $i, j \in I$.

Let $H$ be a real Hilbert space and let $I$ be a finite nonempty index set. A finite set $\{(x_i, g_i, f_i)\}_{i \in I} \subset H \times H \times \mathbb{R}$ is $\mathcal{F}_{0, \infty}(H)$-interpolable if and only if for all $i, j \in I$,

$$
f_i - f_j - \langle g_j, x_i - x_j \rangle \ge 0.
$$

Necessity is the definition of the convex subdifferential $g_j \in \partial f(x_j)$. For sufficiency, define the piecewise-affine convex minorant

$$
\underline{f}(x) := \max_{j \in I} \bigl(f_j + \langle g_j, x - x_j \rangle\bigr) \qquad (x \in H).
$$

As a finite pointwise maximum of continuous affine functions, $\underline{f}$ is finite-valued, continuous, and convex on $H$, hence lies in $\mathcal{F}_{0, \infty}(H)$. For each $i \in I$, the hypothesis gives $f_j + \langle g_j, x_i - x_j \rangle \le f_i$ for every $j \in I$ with equality at $j = i$, so $\underline{f}(x_i) = f_i$. Moreover, $\underline{f}(x) \ge f_i + \langle g_i, x - x_i \rangle = \underline{f}(x_i) + \langle g_i, x - x_i \rangle$ for all $x \in H$, so $g_i \in \partial \underline{f}(x_i)$. Every convex interpolant $f$ satisfies $\underline{f}(x) \le f(x) \le \overline{f}(x)$, where $\overline{f}$ is the largest convex function bounded above by $f_i$ at each $x_i$ (the convex envelope function of the sampled points).

## Depends on

- [Exact interpolability by a function class](function-class-interpolability.md)
- [Subdifferential of a convex function](../../../optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)

## Proof depends on

- [Exact interpolability by a function class](function-class-interpolability.md)
- [Subdifferential of a convex function](../../../optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Theorem 1, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
