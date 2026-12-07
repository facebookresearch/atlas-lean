# Powers of the Euclidean distance

Let $E$ be a real normed vector space with norm $\|\cdot\|$, and let $\alpha > 0$. The function
$\ell(x, y) = \|x - y\|^\alpha$ is a [semi-metric](semi-metric.md) on $E$, and:

- if $\alpha \le 1$, it is a metric: $\ell(x, z) \le \ell(x, y) + \ell(y, z)$ for all $x, y, z \in E$;
- if $\alpha > 1$ and $E$ has a nonzero vector, it does not satisfy the triangle inequality:
  $\ell(x, z) > \ell(x, y) + \ell(y, z)$ for some $x, y, z \in E$.

The setting of the sources, $\mathbb{R}^D$ with the Euclidean norm and an integer $D \ge 1$, is a special case: it is a
real normed vector space with a nonzero vector.

## Sources

- R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its smoothness*, Advances
  in Neural Information Processing Systems 24 (NeurIPS 2011), Section 2, remark after Assumption 1.
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.2.2, remark after Assumption 1.
