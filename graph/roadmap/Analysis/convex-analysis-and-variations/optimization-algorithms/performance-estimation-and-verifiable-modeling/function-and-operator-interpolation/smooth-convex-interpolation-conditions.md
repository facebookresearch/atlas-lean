# Smooth convex interpolation conditions

For $0 < L < \infty$, a finite set $\{(x_i, g_i, f_i)\}_{i \in I}$ in $H \times H \times \mathbb{R}$ is $\mathcal{F}_{0, L}(H)$-interpolable if and only if $f_i - f_j - \langle g_j, x_i - x_j \rangle \ge \frac{1}{2L}\|g_i - g_j\|^2$ holds for all $i, j \in I$.

Let $H$ be a real Hilbert space, let $0 < L < \infty$, and let $I$ be a finite nonempty index set. A finite set $\{(x_i, g_i, f_i)\}_{i \in I} \subset H \times H \times \mathbb{R}$ is $\mathcal{F}_{0, L}(H)$-interpolable if and only if for all $i, j \in I$,

$$
f_i - f_j - \langle g_j, x_i - x_j \rangle - \frac{1}{2L}\|g_i - g_j\|^2 \ge 0.
$$

Necessity follows from the Baillon–Haddad theorem. For sufficiency, define conjugate data $y_i := g_i$, $s_i := x_i - \frac{1}{L}g_i$, and $h_i := \langle x_i, g_i \rangle - f_i - \frac{1}{2L}\|g_i\|^2$. A direct algebraic expansion verifies that the hypothesis is equivalent to $h_j - h_i - \langle s_i, y_j - y_i \rangle \ge 0$ for all $i, j \in I$. By piecewise-linear convex interpolation, there exists $h \in \mathcal{F}_{0, \infty}(H)$ with $h(y_i) = h_i$ and $s_i \in \partial h(y_i)$. Setting $f := \bigl(h + \frac{1}{2L}\|\cdot\|^2\bigr)^*$ (the Fenchel conjugate of a $\frac{1}{L}$-strongly convex function, equivalently the Moreau envelope of $h^*$) produces a function $f \in \mathcal{F}_{0, L}(H)$ satisfying $f(x_i) = f_i$ and $\nabla f(x_i) = g_i$ for every $i \in I$.

## Depends on

- [Exact interpolability by a function class](function-class-interpolability.md)
- [Baillon–Haddad theorem](baillon-haddad-equivalence.md)
- [Convex interpolability via piecewise-linear extension](convex-interpolability-via-piecewise-linear-extension.md)

## Proof depends on

- [Baillon–Haddad theorem](baillon-haddad-equivalence.md)
- [Convex interpolability via piecewise-linear extension](convex-interpolability-via-piecewise-linear-extension.md)
- [Fenchel conjugate](../../../optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-conj.md)
- [Fenchel–Moreau theorem](../../../optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-moreau.md)

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Theorem 4 (with $\mu = 0$), [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
