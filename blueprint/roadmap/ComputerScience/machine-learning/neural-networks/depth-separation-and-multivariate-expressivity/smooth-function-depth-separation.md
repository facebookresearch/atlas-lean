# Depth-width separation for the Euclidean ball and smooth functions

Approximating the Euclidean unit-ball indicator in $\mathbb{R}^d$ requires exponential width at depth two, while depth three suffices, while univariate $x^2$ needs $\Omega(\varepsilon^{-1/2})$ neurons at depth two.

Let $d \ge 2$ be an integer and let $\sigma : \mathbb{R} \to \mathbb{R}$ be an activation; Safran and Shamir's Assumptions 1 and 2 on $\sigma$ (which include ReLU) are imposed where stated.

1. **Ball-indicator lower bound (Safran and Shamir, Theorem 1).** Under Assumptions 1 and 2, there are universal constants $c_1, c_2 > 0$ such that for sufficiently large $d$, every nonsingular matrix $A$, every vector $b$ and every $r > 0$, with $f(x) = \mathbf{1}\{\|A x + b\|_2 \le r\}$, there is a continuous probability distribution $\gamma$ on $\mathbb{R}^d$ such that every 2-layer network $h$ with activation $\sigma$ and width at most $c_1 e^{c_1 d}$ satisfies

    $$
    \int_{\mathbb{R}^d} \bigl(h(x) - f(x)\bigr)^2 \, d\gamma(x) \ge \frac{c_2}{d^4}.
    $$

    The unit-ball indicator $f_d(x) = \mathbf{1}\{\|x\|_2 \le 1\}$ ($A = I$, $b = 0$, $r = 1$) is an example.

2. **Ball-indicator upper bound (Safran and Shamir, Theorem 2).** Under Assumption 1 alone, for every continuous probability distribution $\mu$ on $\mathbb{R}^d$ and every $\delta > 0$ there is a 3-layer network with activation $\sigma$ whose squared $L^2(\mu)$ error on $f_d$ is at most $\delta$.

3. **Curvature lower bound (Safran and Shamir, Definition 1 and Theorem 4).** For a $C^2$ function $f$ on $[0, 1]^d$ with the uniform measure $\mu_d$ and $\lambda > 0$, let $\sigma_\lambda(f)$ be the supremum of $\mu_d(A)$ over all unit vectors $v$ and all connected measurable sets $A \subseteq [0, 1]^d$ such that $v^\top \nabla^2 f(x) v \ge \lambda$ for all $x \in A$. Any ReLU network of depth $\ell$ and width $m$ incurs squared $L^2(\mu_d)$ error at least $c \lambda^2 \sigma_\lambda(f)^5 / (2 m)^{4\ell}$ for a universal constant $c > 0$.

4. **Quadratic lower bound (Safran and Shamir, Theorem 9).** For any quadratic $p(x) = p_2 x^2 + p_1 x + p_0$ and any piecewise affine function $g$ on $[0, 1]$ with $k$ affine pieces, $\int_0^1 (p - g)^2 \ge p_2^2 / (180 k^4)$.

## Remarks

- Theorem 2 as printed gives the width $\max\{8 c_\sigma d^2 / \delta,\, c_\sigma / \sqrt{2\delta}\}$, independent of $\mu$; this page does not state that width.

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

1. **Piecewise-linear $L^2$ lower bound and the width bound for $x^2$ (Theorem 9).** Prove that on any interval of length $h$ the best affine approximation to a quadratic with leading coefficient $p_2$ has squared $L^2$ error $p_2^2 h^5 / 180$, and sum over the $k$ pieces with Hölder's inequality. A 2-layer ReLU network of width $m$ is piecewise affine with at most $m + 1$ pieces, so for $x \mapsto x^2$ its squared error is at least $1/(180 (m+1)^4)$; taking a square root, $L^2([0,1])$ error at most $\varepsilon$ needs width $\Omega(\varepsilon^{-1/2})$, compared with depth and size $O(\ln(1/\varepsilon))$ for a deep ReLU network.
2. **Ball-indicator lower and 3-layer upper bounds (Theorems 1 and 2).** Express the Eldan–Shamir hard function as a linear combination of rescaled Euclidean-ball indicators to deduce the $\ge c_2 / d^4$ 2-layer lower bound, and construct the 3-layer network approximating $\|x\|_2^2$ followed by a threshold.

## Sources

- I. Safran and O. Shamir, *Depth-width tradeoffs in approximating natural functions with neural networks*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017), PMLR 70, 2979–2987, Theorems 1, 2, 4, and 9. <https://proceedings.mlr.press/v70/safran17a.html>
