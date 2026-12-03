# Set of ε-optimal points

Let $\mathcal X$ be a set and let $f \colon \mathcal X \to \mathbb{R}$ attain its maximum $f^*$: $f(x) \le f^*$ for
every $x \in \mathcal X$, and $f^* = f(x^*)$ for some $x^* \in \mathcal X$. For $\varepsilon > 0$, the set of
*$\varepsilon$-optimal points* of $f$ is

$$
\mathcal X_\varepsilon = \{x \in \mathcal X : f(x) \ge f^* - \varepsilon\}.
$$

## Sources

- R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its smoothness*, Advances in
  Neural Information Processing Systems 24 (NeurIPS 2011), Section 3.2, before Definition 1 ("the set of
  $\varepsilon$-optimal states"), with $f^* = f(x^*)$ for a global optimizer $x^*$ as in Assumption 2.
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.3.1.
