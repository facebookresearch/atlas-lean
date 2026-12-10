# The class of smooth strongly convex functions

For a real Hilbert space $H$ and parameters $0 \le \mu < L \le \infty$, the class $\mathcal{F}_{\mu, L}(H)$ consists of all proper, lower semicontinuous, $\mu$-strongly convex functions $f \colon H \to \mathbb{R} \cup \{+\infty\}$ that are $L$-smooth when $L < \infty$.

Let $H$ be a real Hilbert space and let $0 \le \mu < L \le \infty$. A function $f \colon H \to \mathbb{R} \cup \{+\infty\}$ belongs to $\mathcal{F}_{\mu, L}(H)$ when:

- $f$ is proper ($\operatorname{dom} f := \{x \in H : f(x) < +\infty\} \neq \emptyset$) and lower semicontinuous;
- $f - \frac{\mu}{2}\|\cdot\|^2$ is convex on $H$ (for $\mu = 0$ this is ordinary convexity; for $\mu > 0$ this is $\mu$-strong convexity);
- if $L < \infty$, then $\operatorname{dom} f = H$, $f$ is Fréchet differentiable on $H$, and its gradient $\nabla f \colon H \to H$ is $L$-Lipschitz continuous, meaning $\|\nabla f(x) - \nabla f(y)\| \le L\|x - y\|$ for all $x, y \in H$; if $L = \infty$, no differentiability or smoothness condition is imposed.

When $0 < \mu < L < \infty$, the quadratic-shift map $f \mapsto \phi$ defined by

$$
\phi(x) = f(x) - \frac{\mu}{2}\|x\|^2
$$

gives a bijection between $\mathcal{F}_{\mu, L}(H)$ and $\mathcal{F}_{0, L - \mu}(H)$, with $\nabla \phi(x) = \nabla f(x) - \mu x$. Extending $\mu$ to negative values yields the smooth nonconvex class $\mathcal{F}_{-L, L}(H)$ ($0 < L < \infty$) of Fréchet differentiable functions with $L$-Lipschitz gradient, where $f \in \mathcal{F}_{-L, L}(H)$ holds precisely when $f + \frac{L}{2}\|\cdot\|^2 \in \mathcal{F}_{0, 2L}(H)$.

## Depends on

- [First-order condition for strong convexity](../../gradient-descent/add-inner-add-le-of-strong-convex-on.md)
- [Descent lemma](../../gradient-descent/gradient-descent-descent-lemma.md)
- [Strong convexity modulus is at most the smoothness constant](../../gradient-descent/le-of-strong-convex-on-of-lipschitz-with.md)

## Proof depends on

- [First-order condition for strong convexity](../../gradient-descent/add-inner-add-le-of-strong-convex-on.md)
- [Descent lemma](../../gradient-descent/gradient-descent-descent-lemma.md)
- [Strong convexity modulus is at most the smoothness constant](../../gradient-descent/le-of-strong-convex-on-of-lipschitz-with.md)

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Section 2 and Definition 1, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Exact worst-case performance of first-order methods for composite convex optimization," *SIAM Journal on Optimization* 27(3):1283–1313, 2017, Section 3.3, [doi:10.1137/16M108104X](https://doi.org/10.1137/16M108104X).
