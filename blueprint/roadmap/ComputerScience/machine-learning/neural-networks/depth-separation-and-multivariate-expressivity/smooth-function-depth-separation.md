# Depth-width separation for the Euclidean ball and smooth functions

Approximating the Euclidean unit-ball indicator in $\mathbb{R}^d$ requires exponential width at depth two versus polynomial width at depth three, while univariate $x^2$ needs $\Omega(\varepsilon^{-1/2})$ neurons at depth two.

Let $d \ge 2$ be an integer and let $\sigma : \mathbb{R} \to \mathbb{R}$ satisfy the Eldan–Shamir activation assumptions (which include ReLU).

1. **Ball-indicator separation (Safran and Shamir, Theorems 1 and 2).** Let $f_d(x) = \mathbf{1}\{\|x\|_2 \le 1\}$ be the indicator of the Euclidean unit ball in $\mathbb{R}^d$. For sufficiently large $d$, there exists a continuous probability distribution $\gamma$ on $\mathbb{R}^d$ (constructed explicitly from the Eldan–Shamir radial measure) and universal constants $c_1, c_2 > 0$ such that every 2-layer network $h$ with activation $\sigma$ and width at most $c_1 e^{c_1 d}$ satisfies

    $$
    \int_{\mathbb{R}^d} \bigl(h(x) - f_d(x)\bigr)^2 \, d\gamma(x) \ge \frac{c_2}{d^4}.
    $$

    Conversely, for any continuous probability distribution $\mu$ on $\mathbb{R}^d$ and any $\delta > 0$, there exists a 3-layer network with activation $\sigma$ and width at most $\max\{8 c_\sigma d^2 / \delta,\, c_\sigma / \sqrt{2\delta}\}$ (for an activation constant $c_\sigma$) achieving squared $L^2(\mu)$ error at most $\delta$ on $f_d$.

2. **Smooth curvature and quadratic lower bounds (Safran and Shamir, Definition 1 and Theorems 4 and 9).** For a $C^2$ function $f$ on $[0, 1]^d$ and $\lambda > 0$, let $\sigma_\lambda(f)$ denote the largest uniform measure $\mu_d(A)$ of a connected subset $A \subseteq [0, 1]^d$ on which $v^\top \nabla^2 f(x) v \ge \lambda$ for a fixed unit vector $v$ and all $x \in A$. Any ReLU network of depth $\ell$ and width $m$ incurs squared $L^2(\mu_d)$ error at least $c \lambda^2 \sigma_\lambda(f)^5 / (2 m)^{4\ell}$ (for a universal constant $c > 0$). In particular, for $x \mapsto x^2$ on $[0, 1]$, any 2-layer ReLU network achieving $L^2([0, 1])$ error at most $\varepsilon > 0$ requires width $\Omega(\varepsilon^{-1/2})$, compared to depth and size $O(\ln(1/\varepsilon))$ in a deep ReLU network.

## Depends on

- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [Two-layer ReLU network with bias](../../supervised-learning/two-layer-neural-networks-and-barron-space/two-layer-re-lubias.md)
- [Deep ReLU approximation of squaring and multiplication](../universal-approximation-and-barron-theory/relu-squaring-and-multiplication-approximation.md)

## Proof depends on

- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [Two-layer ReLU network with bias](../../supervised-learning/two-layer-neural-networks-and-barron-space/two-layer-re-lubias.md)
- [Piece-count bound for univariate ReLU networks](../piece-count-bounds-for-univariate-relu-networks/net-pieces-le.md)
- [Deep ReLU approximation of squaring and multiplication](../universal-approximation-and-barron-theory/relu-squaring-and-multiplication-approximation.md)

## Expansion

A complete expansion separates the two regimes:

1. **Piecewise-linear $L^2$ lower bound for $x^2$ (Theorem 9).** Prove that on any interval $[a, b]$ of length $h$, the best affine approximation to $x^2$ in $L^2([a, b])$ has squared error $h^5 / 180$; summing over $m+1$ pieces and applying Hölder's inequality gives total squared error $\ge 1 / (180 (m+1)^4)$, hence $L^2$ error $\Omega(m^{-2})$.
2. **Ball-indicator lower and 3-layer upper bounds (Theorems 1 and 2).** Express the Eldan–Shamir hard function as a linear combination of rescaled Euclidean-ball indicators to deduce the $\ge c_2 / d^4$ 2-layer lower bound, and construct the 3-layer network approximating $\|x\|_2^2$ followed by a threshold.

## Sources

- I. Safran and O. Shamir, *Depth-width tradeoffs in approximating natural functions with neural networks*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017), PMLR 70, 2979–2987, Theorems 1, 2, 4, and 9. <https://proceedings.mlr.press/v70/safran17a.html>
