# Powers of the Euclidean distance

Let $D \ge 1$ be an integer, $\|\cdot\|$ the Euclidean norm on $\mathbb{R}^D$, and $\alpha > 0$. The function
$\ell(x, y) = \|x - y\|^\alpha$ is a [semi-metric](semi-metric.md) on $\mathbb{R}^D$, and:

- if $\alpha \le 1$, it is a metric: $\ell(x, z) \le \ell(x, y) + \ell(y, z)$ for all $x, y, z \in \mathbb{R}^D$;
- if $\alpha > 1$, it does not satisfy the triangle inequality: $\ell(x, z) > \ell(x, y) + \ell(y, z)$ for some
  $x, y, z \in \mathbb{R}^D$.

## Sources

- R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its smoothness*, Advances
  in Neural Information Processing Systems 24 (NeurIPS 2011), Section 2, remark after Assumption 1.
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.2.2, remark after Assumption 1.

## Depends on

- [Semi-metric](semi-metric.md)
- [Normed vector space](../../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
