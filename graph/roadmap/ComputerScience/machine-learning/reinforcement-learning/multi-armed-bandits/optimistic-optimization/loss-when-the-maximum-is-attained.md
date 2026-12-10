# Loss when the maximum is attained

Let $f \colon \mathcal X \to \mathbb{R}$ and $x_0 \in \mathcal X$ with $f(y) \le f(x_0)$ for every $y \in \mathcal X$.
Then the [loss](loss.md) of every point $x \in \mathcal X$ for $f$ is $f(x_0) - f(x)$.

So, when $f$ attains its maximum $f^* = \max_{\mathcal X} f$, an optimization algorithm that returns the point $x(n)$
has the loss $r_n = f^* - f(x(n))$.

## Sources

- R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its smoothness*, Advances in
  Neural Information Processing Systems 24 (NeurIPS 2011), Section 1, equation (1).
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Chapter 3, equation (3.1).
