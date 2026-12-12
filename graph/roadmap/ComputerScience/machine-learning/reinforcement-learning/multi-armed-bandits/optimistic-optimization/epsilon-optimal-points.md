# Set of ε-optimal points

Let $\mathcal X$ be a set and $f \colon \mathcal X \to \mathbb{R}$ a function, and let $f^*$ be the supremum in
$\mathbb{R}$ of the values of $f$: their least upper bound when $\mathcal X$ is nonempty and $f$ is bounded above, and
$0$ by convention otherwise. For a real number $\varepsilon$, the set of *$\varepsilon$-optimal points* of $f$ is

$$
\mathcal X_\varepsilon = \{x \in \mathcal X : f(x) \ge f^* - \varepsilon\}.
$$

The sources take a function that attains its maximum, $f^* = f(x^*)$ for some $x^* \in \mathcal X$, and
$\varepsilon > 0$, a special case.

## Sources

- R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its smoothness*, Advances in
  Neural Information Processing Systems 24 (NeurIPS 2011), Section 3.2, before Definition 1 ("the set of
  $\varepsilon$-optimal states"), with $f^* = f(x^*)$ for a global optimizer $x^*$ as in Assumption 2.
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.3.1.
