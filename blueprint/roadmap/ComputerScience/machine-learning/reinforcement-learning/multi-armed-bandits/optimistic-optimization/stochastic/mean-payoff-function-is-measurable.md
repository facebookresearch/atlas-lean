# The mean-payoff function is measurable with values in the unit interval

Let $\nu$ be a Markov kernel from a measurable space $\mathcal X$ to $[0, 1]$. Its
[mean-payoff function](mean-payoff-function.md) $f$ is measurable and takes values in $[0, 1]$.

## Proof

The integral of a measurable function against a Markov kernel depends measurably on the starting point, so $f$ is
measurable. As $\nu_x$ is a probability measure on $[0, 1]$ and $0 \le y \le 1$ there, $0 \le f(x) \le 1$.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 2, where the mean-payoff function is measurable and
  takes values in $[0, 1]$.
- Mathlib, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  `MeasureTheory.StronglyMeasurable.integral_kernel_prod_right` in `Mathlib/Probability/Kernel/MeasurableIntegral.lean`:
  the integral against a kernel of a strongly measurable function depends measurably on the starting point.

## Depends on

- [Mean-payoff function](mean-payoff-function.md)
- [Noisy evaluations](noisy-evaluations.md)
- [Measurable function](../../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Monotonicity of the integral of integrable functions](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Integral of a constant](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)
