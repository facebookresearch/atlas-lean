# Deep ReLU approximation of multiplication

This page is about approximating the product $xy$ of two real numbers on a bounded square $[-M, M]^2$ by a deep ReLU network. It also covers how the depth and size of such a network grow with the accuracy $\varepsilon$ and the bound $M$.

A ReLU network computes a function through layers of computation units. Each unit applies the rectified linear unit $\sigma(t) = \max(0, t)$ to an affine combination of the outputs of earlier layers. The depth of the network is its number of layers, and its size is measured by its number of nonzero weights and computation units. The network $\tilde{\times}_{M, \varepsilon}$ below takes two real inputs $(x, y)$ and returns one real output. In its bound, $c_1$ denotes a universal positive constant that depends neither on $M$ nor on $\varepsilon$, and $c_2(M)$ denotes a constant that depends only on $M$. Here $\ln$ is the natural logarithm.

**Theorem.** Approximate multiplication (Yarotsky, Proposition 3). For every $M > 0$ and $\varepsilon \in (0, 1)$ there is a ReLU network $\tilde{\times}_{M, \varepsilon} : \mathbb{R}^2 \to \mathbb{R}$ of depth and size at most $c_1 \ln(1/\varepsilon) + c_2(M)$ (for a universal $c_1 > 0$ and a constant $c_2(M)$ depending only on $M$) such that $|\tilde{\times}_{M,\varepsilon}(x, y) - xy| \le \varepsilon$ for all $(x, y) \in [-M, M]^2$, and $\tilde{\times}_{M,\varepsilon}(x, y) = 0$ for **all** $(x, y) \in \mathbb{R}^2$ with $x = 0$ or $y = 0$.

The construction (reducing to $M \ge 1$) applies the polarization identity

$$
xy = 2 M^2 \left( \left(\frac{|x + y|}{2M}\right)^2 - \left(\frac{|x|}{2M}\right)^2 - \left(\frac{|y|}{2M}\right)^2 \right)
$$

with three copies of $f_m$. Here $f_m(x) = x - \sum_{s=1}^{m} 4^{-s} g_s(x)$ on $[0, 1]$, where $g_s$ is the $s$-fold iterate of the tent map $g(x) = \min(2x, 2 - 2x)$, as on [Deep ReLU sawtooth approximation of squaring](deep-relu-sawtooth-approximation-of-squaring.md).

## Remarks

- Equation (4) of the arXiv v3 copy prints the prefactor $M^2/8$ where this page has $2M^2$; the journal printing was not checked.

## Depends on

- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [Deep ReLU sawtooth approximation of squaring](deep-relu-sawtooth-approximation-of-squaring.md)

## Proof depends on

- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [Iterated tent map](../iterated-tent-map-as-a-feedforward-relu-network/tent-iter.md)
- [The tent network computes the iterated tent map](../iterated-tent-map-as-a-feedforward-relu-network/tent-net-forward.md)
- [Deep ReLU sawtooth approximation of squaring](deep-relu-sawtooth-approximation-of-squaring.md)

## Sources

- D. Yarotsky, *Error bounds for approximations with deep ReLU networks*, Neural Networks 94 (2017), 103–114, Proposition 3. <https://doi.org/10.1016/j.neunet.2017.07.002>
