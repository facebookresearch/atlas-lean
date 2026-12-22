# Mean-payoff function

Let $\mathcal X$ be a set and $(\nu_x)_{x \in \mathcal X}$ a family of measures on $[0, 1]$, such as the laws of the
rewards at the points of $\mathcal X$. Its *mean-payoff function* is the function $f \colon \mathcal X \to \mathbb{R}$
given by $f(x) = \int y \, d\nu_x(y)$, the
[Bochner integral](../../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
of $y \mapsto y$ against $\nu_x$. When $\nu_x$ is a
[probability measure](../../../../../../../Probability/foundations/probability-measures/is-probability-measure.md),
$f(x)$ is the mean of the reward at $x$.

## Remarks

*The source.* Bubeck, Munos, Stoltz and Szepesvári take a measurable space of arms and, at each arm $x$, a probability
law $M_x$ on the reals with a first moment, and define the mean payoff $f(x) = \int y \, dM_x(y)$; they assume that
$f$ is measurable, and that every $M_x$ is supported in $[0, 1]$ (p. 1659). With rewards in $[0, 1]$, as on the other
pages of the stochastic setting, their laws are the families of probability measures on $[0, 1]$, a case of the
statement above, which also takes any measures and no σ-algebra on $\mathcal X$.

*Noisy evaluations.* A Markov kernel from a measurable space $\mathcal X$ to $[0, 1]$, the
[noisy evaluations](noisy-evaluations.md) of the interaction pages, gives the family $x \mapsto \nu_x$ of probability
measures. In that case the mean-payoff function is [measurable](mean-payoff-function-is-measurable.md), which the
source assumes.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 2 (p. 1659).
- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Section 4.7
  (p. 66), the bandit environment as a probability kernel, for the kernel case in the remarks.
  <https://tor-lattimore.com/downloads/book/book.pdf>
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.4.
