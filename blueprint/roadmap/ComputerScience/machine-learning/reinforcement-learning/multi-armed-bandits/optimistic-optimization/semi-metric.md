# Semi-metric

A *semi-metric* on a set $\mathcal X$ is a function $\ell \colon \mathcal X \times \mathcal X \to [0, \infty)$ such that,
for all $x, y \in \mathcal X$, $\ell(x, y) = \ell(y, x)$, and $\ell(x, y) = 0$ if and only if $x = y$. It need not
satisfy the triangle inequality. For $x \in \mathcal X$ and $r > 0$, the *$\ell$-ball* of radius $r$ centered at $x$ is

$$
B_\ell(x, r) = \{y \in \mathcal X : \ell(x, y) < r\};
$$

it contains $x$.

The sources do not say whether balls are open or closed; balls are open here.

## Sources

- R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its smoothness*, Advances
  in Neural Information Processing Systems 24 (NeurIPS 2011), Assumption 1.
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.2.2, Assumption 1.
