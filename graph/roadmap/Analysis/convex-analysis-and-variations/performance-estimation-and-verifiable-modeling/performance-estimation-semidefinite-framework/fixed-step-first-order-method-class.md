# Fixed-step linear first-order methods

A fixed-step linear first-order method (FSLFOM) generates $N$ iterates $x_1, \dots, x_N$ from an initial point $x_0$ by taking predetermined linear combinations of past gradients, $x_k = x_0 - \sum_{j=0}^{k-1} h_{k, j} g_j$, encoded by a lower-triangular step array $\mathbf{h}$.

Let $H$ be a real Hilbert space, let $N \ge 1$, and let $\mathbf{h} = (h_{k, j})_{1 \le k \le N,\, 0 \le j < k}$ be a lower-triangular array of real step-size coefficients. Given a function $f \in \mathcal{F}_{\mu, L}(H)$ (with $L < \infty$, or a subgradient oracle $g_j \in \partial f(x_j)$ when $L = \infty$) and a starting point $x_0 \in H$, the **fixed-step linear first-order method** associated with $\mathbf{h}$ produces the trajectory $(x_0, x_1, \dots, x_N)$ defined by

$$
x_k = x_0 - \sum_{j=0}^{k-1} h_{k, j} g_j, \qquad g_j \in \partial f(x_j) \qquad (k = 1, \dots, N).
$$

Fixed-step gradient descent corresponds to $h_{k, j} = h_j$ independent of $k$ (so $x_k = x_{k-1} - h_{k-1} g_{k-1}$). Polyak's Heavy-Ball method, Nesterov's accelerated gradient method, the Optimized Gradient Method (OGM), and silver step schedules are all instances of FSLFOMs, since every iterate $x_k - x_\star$ is an explicit linear combination of $x_0 - x_\star$ and the oracle outputs $g_0, \dots, g_{k-1}$. Adding implicit (proximal) steps generalizes the class to fixed-step linear composite and operator-splitting methods in which $x_k$ is an affine combination of $x_0$ and both explicit gradients and implicit subgradients.

## Depends on

- [The class of smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-function-class.md)
- [Gradient descent with a step schedule](../../gradient-descent/gradient-descent-trajectory.md)
- [The black-box first-order oracle model](../../lower-complexity-bounds-for-first-order-methods/black-box-first-order-oracle-model.md)

## Proof depends on

- [The class of smooth strongly convex functions](../function-and-operator-interpolation/smooth-strongly-convex-function-class.md)
- [Gradient descent with a step schedule](../../gradient-descent/gradient-descent-trajectory.md)

## Sources

- Y. Drori and M. Teboulle, "Performance of first-order methods for smooth convex minimization: a novel approach," *Mathematical Programming* 145(1–2):451–482, 2014, Section 2, [doi:10.1007/s10107-013-0653-0](https://doi.org/10.1007/s10107-013-0653-0).
- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Section 3, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
