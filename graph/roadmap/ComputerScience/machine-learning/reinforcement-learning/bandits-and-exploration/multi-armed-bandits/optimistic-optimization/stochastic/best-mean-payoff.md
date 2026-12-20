# Best mean payoff

Let $(\nu_x)_{x \in \mathcal X}$ be a family of measures on $[0, 1]$ indexed by a nonempty set $\mathcal X$, with
[mean-payoff function](mean-payoff-function.md) $f$. The *best mean payoff* is $f^* = \sup_{x \in \mathcal X} f(x)$, the
supremum in $\mathbb R$, taken to be $0$ when the values of $f$ are not bounded above. When every $\nu_x$ is a
[probability measure](../../../../../../../Probability/foundations/probability-measures/is-probability-measure.md),
$f$ takes values in $[0, 1]$, so $f^*$ is the least upper bound of the values of $f$, the best expected reward of a
single evaluation.

## Remarks

*The source.* Bubeck, Munos, Stoltz and Szepesvári define $f^* = \sup_{x \in \mathcal X} f(x)$, the highest payoff
one round can yield in expectation (p. 1659), for their probability laws supported in $[0, 1]$, the case of probability measures
above. Then $0 \le f(x) \le 1$ for every $x$, as $0 \le y \le 1$ on $[0, 1]$, so $f^*$ lies in $[0, 1]$.

*Noisy evaluations.* For the [noisy evaluations](noisy-evaluations.md) of the interaction pages, a Markov kernel, the
family is $x \mapsto \nu_x$, and the mean-payoff function is
[measurable with values in the unit interval](mean-payoff-function-is-measurable.md).

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 2 (p. 1659).
- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Section 4.7
  (p. 66), the bandit environment as a probability kernel, for the kernel case in the remarks.
  <https://tor-lattimore.com/downloads/book/book.pdf>
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.4.
