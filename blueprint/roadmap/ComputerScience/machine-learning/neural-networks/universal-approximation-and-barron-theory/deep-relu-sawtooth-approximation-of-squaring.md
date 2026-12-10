# Deep ReLU sawtooth approximation of squaring

This page is about how well a deep ReLU network built from iterated tent maps can approximate the squaring function $x \mapsto x^2$ on the unit interval $[0,1]$. It also covers how the depth and size of that network grow with the accuracy asked for.

Let $g(x) = \min(2x, 2 - 2x)$ for $x \in [0, 1]$ be the tent map and let $g_s = g^{\circ s}$ denote its $s$-fold iterate for integers $s \ge 1$. A feedforward ReLU network computes a function through layers of computation units. Each unit applies the rectified linear unit $\sigma(t) = \max(0, t)$ to an affine combination of the outputs of earlier layers. The depth of the network is its number of layers, and its size is measured by its number of nonzero weights and computation units. The dyadic grid points of level $m$ are the numbers $k / 2^m$ for integers $0 \le k \le 2^m$. Here $\lceil t \rceil$ is the least integer at least $t$, $\log_2$ is the base-2 logarithm, $\ln$ is the natural logarithm, and $O(\cdot)$ means a bound up to an absolute constant factor.

**Theorem.** Exact sawtooth approximation of squaring (Yarotsky, Proposition 2). For every integer $m \ge 1$, the continuous piecewise-linear function $f_m : [0, 1] \to \mathbb{R}$ defined by $f_m(x) = x - \sum_{s=1}^{m} 4^{-s} g_s(x)$ interpolates $x \mapsto x^2$ at every dyadic grid point $k / 2^m$ ($0 \le k \le 2^m$) and satisfies the sharp uniform error bound $\sup_{x \in [0, 1]} \bigl|x^2 - f_m(x)\bigr| = 2^{-2m - 2}$. Moreover, $f_m$ is computed by a feedforward ReLU network of depth $O(m)$ and $O(m)$ nonzero weights and computation units. For every $\varepsilon \in (0, 1)$, choosing $m = \lceil \frac{1}{2}\log_2(1/\varepsilon) \rceil$ gives uniform error at most $\varepsilon$ with depth and size $O(\ln(1/\varepsilon) + 1)$.

## Depends on

- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [Iterated tent map](../iterated-tent-map-as-a-feedforward-relu-network/tent-iter.md)

## Proof depends on

- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [Iterated tent map](../iterated-tent-map-as-a-feedforward-relu-network/tent-iter.md)
- [The tent network computes the iterated tent map](../iterated-tent-map-as-a-feedforward-relu-network/tent-net-forward.md)

## Sources

- D. Yarotsky, *Error bounds for approximations with deep ReLU networks*, Neural Networks 94 (2017), 103–114, Proposition 2. <https://doi.org/10.1016/j.neunet.2017.07.002>
