# Gaussian tail integral against data of Gaussian growth

Let $n \ge 1$ and $c > 0$, and let $p_t(z) = (2 \pi t)^{-n/2} \exp(-|z|^2 / (2t))$ for $t > 0$ and $z \in \mathbb R^n$. Then for all $x \in \mathbb R^n$, $\delta \ge 0$ and $0 < t \le 1/(4c)$

$$
\int_{|x - y| \ge \delta} p_t(x - y)\, e^{c |y|^2 / 2}\, dy \le 2^n \exp\Bigl( c |x|^2 - \frac{\delta^2}{8t} \Bigr) .
$$

In particular, for every bounded set $B \subset \mathbb R^n$ and every $\delta > 0$ the integral tends to $0$ uniformly for $x \in B$ as $t \downarrow 0$.

In terms of the [heat kernel](../heat-kernel.md) $\Phi$ with the time $t/2$, $p_t(z) = \Phi(t/2, z)$.

## Depends on

- [Fundamental solution of the heat equation](../heat-kernel.md)
- [Euclidean space $\mathbb{R}^n$](../../../../function-spaces/sobolev-embedding-theorem/e.md)

## Proof depends on

- [The heat kernel has total mass one](../integral-heat-kernel.md), for the integral of $\exp(-|z|^2 / (8t))$ over $\mathbb R^n$

## Expansion

A good expansion bounds $|y|^2$ by $2|x|^2 + 2|x - y|^2$ and takes half of the remaining Gaussian exponent out of the integral.

## Sources

- ATLAS, [Fundamental solution of the heat equation](../heat-kernel.md), for the heat kernel only. The bound is derived here.
