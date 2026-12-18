# Michel–Mischler–Perthame general relative entropy theorem

This node covers the General Relative Entropy (GRE) principle of P. Michel, S. Mischler, and B. Perthame (2004, 2005) for linear and conservative structured-population transport, renewal, and growth–fragmentation PDEs. Consider an abstract evolution equation $\partial_t n = \mathcal{L} n$ (such as the renewal equation $\partial_t n + \partial_x n + d(x)n = 0$ with $n(t, 0) = \int B(x)n(t, x)\,dx$ or the cell-division growth–fragmentation PDE $\partial_t n + \partial_x(g(x)n) + B(x)n = 4 B(2x) n(t, 2x)$) admitting a strictly positive principal eigenelement $(\lambda, N, \phi)$ satisfying $\mathcal{L} N = \lambda N$ and $\mathcal{L}^* \phi = \lambda \phi$ with $\int \phi N = 1$. Michel, Mischler, and Perthame proved that for *every* convex function $H : \mathbb{R} \to \mathbb{R}$, the rescaled density $\tilde{n}(t, x) = e^{-\lambda t} n(t, x)$ satisfies the exact entropy dissipation inequality

$$
\frac{d}{dt} \int \phi(x)\, N(x)\, H\!\left(\frac{\tilde{n}(t, x)}{N(x)}\right) dx = -D_H(\tilde{n}(t)) \le 0,
$$

yielding unified $L^p$ a priori bounds, uniqueness, and long-time convergence $e^{-\lambda t} n(t, \cdot) \to \bigl(\int \phi n_0\bigr) N$ without requiring compactness of the semigroup.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Statement of the primal and dual Krein–Rutman eigenproblems $\mathcal{L} N = \lambda N$ and $\mathcal{L}^* \phi = \lambda \phi$ for renewal and growth–fragmentation biological PDEs.
2. Derivation of the exact General Relative Entropy identity $\frac{d}{dt}\int \phi N H(\tilde{n}/N) = -D_H(\tilde{n}) \le 0$ for every convex $H$ (with explicit nonnegative dissipation functional $D_H$).
3. Application of the GRE inequality (with $H(u) = (u - c)^2$ and $H(u) = |u - c|$) to prove long-time convergence of $e^{-\lambda t} n(t, \cdot)$ to the steady size/age profile $N$.

## Sources

- P. Michel, S. Mischler, and B. Perthame, "General relative entropy inequality: an illustration on growth models", *Journal de Mathématiques Pures et Appliquées* 84 (2005), 1235–1260.
- B. Perthame, *Transport Equations in Biology*, Frontiers in Mathematics, Birkhäuser, Basel, 2007.
