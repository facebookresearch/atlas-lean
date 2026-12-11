# Smooth nonconvex interpolation conditions

For $0 < L < \infty$, a finite set $\{(x_i, g_i, f_i)\}_{i \in I}$ is interpolable by a Fréchet differentiable function with $L$-Lipschitz gradient (without convexity) if and only if every pair $(i, j)$ satisfies the symmetric nonconvex quadratic inequality.

Let $H$ be a real Hilbert space, let $0 < L < \infty$, and let $I$ be a finite nonempty index set. Let $\mathcal{F}_{-L, L}(H)$ denote the class of all Fréchet differentiable functions $f \colon H \to \mathbb{R}$ whose gradient satisfies $\|\nabla f(x) - \nabla f(y)\| \le L\|x - y\|$ for all $x, y \in H$. A finite collection $\{(x_i, g_i, f_i)\}_{i \in I} \subset H \times H \times \mathbb{R}$ is $\mathcal{F}_{-L, L}(H)$-interpolable if and only if for all $i, j \in I$,

$$
f_i - f_j - \frac{1}{2}\langle g_i + g_j, x_i - x_j \rangle \ge \frac{1}{4L}\|g_i - g_j\|^2 - \frac{L}{4}\|x_i - x_j\|^2.
$$

Proof reduces directly to smooth convex interpolation via the shift $\phi(x) := f(x) + \frac{L}{2}\|x\|^2$. A differentiable function $f$ has $L$-Lipschitz gradient if and only if $\phi$ is convex and $2L$-smooth, i.e., $\phi \in \mathcal{F}_{0, 2L}(H)$: indeed, $\nabla \phi = \nabla f + L I$ is monotone because $\langle \nabla f(x) - \nabla f(y), x - y \rangle \ge -L\|x - y\|^2$, and $\nabla \phi$ is $2L$-Lipschitz by the triangle inequality, while conversely $2L$-smoothness and convexity of $\phi$ imply $\frac{1}{2L}\|\nabla \phi(x) - \nabla \phi(y)\|^2 \le \langle \nabla \phi(x) - \nabla \phi(y), x - y \rangle$, which rearranges to $\|\nabla f(x) - \nabla f(y)\|^2 \le L^2\|x - y\|^2$. Substituting $\tilde{f}_i = f_i + \frac{L}{2}\|x_i\|^2$ and $\tilde{g}_i = g_i + L x_i$ into the $\mathcal{F}_{0, 2L}(H)$ interpolation inequality yields the displayed condition identically. More generally, the same shift characterizes $\mathcal{F}_{L_-, L_+}(H)$ for any $-\infty < L_- < L_+ < \infty$.

## Depends on

- [The class of smooth strongly convex functions](smooth-strongly-convex-function-class.md)
- [Smooth convex interpolation conditions](smooth-convex-interpolation-conditions.md)

## Proof depends on

- [Baillon–Haddad theorem](baillon-haddad-equivalence.md)
- [Smooth convex interpolation conditions](smooth-convex-interpolation-conditions.md)

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Exact worst-case performance of first-order methods for composite convex optimization," *SIAM Journal on Optimization* 27(3):1283–1313, 2017, Section 3.3 and Theorem 3.10, [doi:10.1137/16M108104X](https://doi.org/10.1137/16M108104X).
