# Noisy evaluations

Let $(\mathcal X, \mathcal A)$ be a measurable space. *Noisy evaluations* on $\mathcal X$ are given by a Markov kernel
$\nu$ from $\mathcal X$ to $[0, 1]$: for every $x \in \mathcal X$, $\nu_x$ is a probability measure on the Borel sets of
$[0, 1]$, and $x \mapsto \nu_x(E)$ is measurable for every Borel set $E$. An *evaluation* at $x$ returns a *reward*
drawn from $\nu_x$.

The paper on StoSOO assumes $\lvert r_t \rvert \le 1$, with the conditional mean of the reward $r_t$ given the point
$x_t$ equal to the value of the function at $x_t$; rewards are taken in $[0, 1]$ here, as in the paper on HOO and in
Section 3.4 of the monograph.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 2.
- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Section 4.7 (the
  environment as a probability kernel), whose rewards in $[0, 1]$ are the case above.
  <https://tor-lattimore.com/downloads/book/book.pdf>
- M. Valko, A. Carpentier and R. Munos, *Stochastic simultaneous optimistic optimization*, Proceedings of the 30th
  International Conference on Machine Learning (ICML 2013), PMLR 28, <https://proceedings.mlr.press/v28/valko13.html>,
  Section 1, equation (1), and Section 4.
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Sections 3.4 and 4.2.

## Depends on

- [σ-algebra](../../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Borel σ-algebra](../../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Probability measure](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
