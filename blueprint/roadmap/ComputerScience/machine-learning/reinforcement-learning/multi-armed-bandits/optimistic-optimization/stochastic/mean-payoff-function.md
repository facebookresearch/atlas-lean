# Mean-payoff function

Let $\nu$ be a Markov kernel from a measurable space $\mathcal X$ to $[0, 1]$, giving
[noisy evaluations](noisy-evaluations.md). Its *mean-payoff function* is the function
$f \colon \mathcal X \to \mathbb{R}$ whose value at $x$ is the mean of the reward of an evaluation at $x$:

$$
f(x) = \int_{[0, 1]} y \, d\nu_x(y).
$$

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 2.
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.4.

## Depends on

- [Noisy evaluations](noisy-evaluations.md)
- [Lebesgue integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
