# Best mean payoff

Let $\nu$ be a Markov kernel from a nonempty measurable space $\mathcal X$ to $[0, 1]$, with
[mean-payoff function](mean-payoff-function.md) $f$. The *best mean payoff* is $f^* = \sup_{x \in \mathcal X} f(x)$, the
best expected reward of a single evaluation.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 2.
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.4.

## Depends on

- [Mean-payoff function](mean-payoff-function.md)
- [The mean-payoff function is measurable with values in the unit interval](mean-payoff-function-is-measurable.md)
