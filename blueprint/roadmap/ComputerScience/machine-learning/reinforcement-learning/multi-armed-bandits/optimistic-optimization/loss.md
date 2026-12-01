# Loss of a returned point

Let $\mathcal X$ be a set and $f \colon \mathcal X \to \mathbb{R}$ a function to maximize. The *loss* of a point
$x \in \mathcal X$ for $f$ is

$$
\sup_{y \in \mathcal X} f(y) - f(x),
$$

where the supremum is that of $\mathbb{R}$ as a conditionally complete lattice: the least upper bound of the values of
$f$ when $f$ is bounded above, and $0$ when $f$ is not bounded above, in which case the loss is $-f(x)$. An optimization
algorithm that returns the point $x(n)$ after a budget $n$ has the loss $r_n = \sup_{\mathcal X} f - f(x(n))$, the loss
of $x(n)$. The loss, also called simple regret, measures the returned point only.

## Sources

- R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its smoothness*, Advances in
  Neural Information Processing Systems 24 (NeurIPS 2011), Section 1, equation (1).
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Chapter 3, equation (3.1).
