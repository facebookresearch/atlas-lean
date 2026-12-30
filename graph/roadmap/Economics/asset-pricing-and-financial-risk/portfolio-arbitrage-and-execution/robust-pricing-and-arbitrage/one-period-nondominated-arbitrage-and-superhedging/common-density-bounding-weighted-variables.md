# One probability density makes each weighted random variable bounded

Let $P$ be a probability measure on a measurable space $(\Omega,\mathcal F)$ and let $g_n:\Omega\to\mathbb R$ be measurable for every integer $n\ge 1$.

There is a bounded measurable function $Z:\Omega\to[0,\infty)$ with $Z>0$ $P$-almost everywhere and $\int_\Omega Z\,dP=1$ such that for each $n\ge 1$ there is a finite constant $C_n\ge 0$ satisfying

$$
Z(\omega)\,|g_n(\omega)|\le C_n \qquad\text{for every }\omega\in\Omega.
$$

The density $Z$ is common to the sequence, but $C_n$ may depend on $n$.

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Lower Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Continuity of measures from below](../../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md)
- [Convergence of the geometric series](../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)
- [First Borel–Cantelli lemma](../../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Continuous maps are Borel measurable](../../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Composition of measurable maps](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md)
- [Measurability of countable infima](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/i-inf.md)
- [Monotonicity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md)
- [Integral of a constant on a set](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)
- [A nonnegative function with integral zero vanishes almost everywhere](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)
- [Positive homogeneity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-nonnegative-additive-homogeneous.md)

## Expansion

Give the tail estimate its own page: for any positive real numbers $\varepsilon_n$, choose finite constants $b_n>0$ with $P(|g_n|>b_n)\le\varepsilon_n$ for every $n\ge 1$. Link it as a proof prerequisite.

## Sources

- The result about bounded products is derived here. For the conventions on probability measures and real random variables only: B. Bouchard and M. Nutz, “Arbitrage and duality in nondominated discrete-time models”, *The Annals of Applied Probability* 25(2):823–859, 2015, [electronic reprint, arXiv:1305.6008v3](https://arxiv.org/abs/1305.6008v3), §1.1, p. 3.
