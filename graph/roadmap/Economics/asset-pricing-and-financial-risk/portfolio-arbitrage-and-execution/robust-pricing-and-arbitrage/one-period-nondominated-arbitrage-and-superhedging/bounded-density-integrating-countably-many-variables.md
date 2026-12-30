# A probability with bounded density integrating countably many random variables

Let $P$ be a probability measure on a measurable space $(\Omega,\mathcal F)$ and let $(g_n)_{n\ge 1}$ be a sequence of measurable functions $\Omega\to\mathbb R$. There is a probability measure $R$ on $(\Omega,\mathcal F)$, equivalent to $P$ and with bounded density $dR/dP$, such that

$$
E_R[|g_n|]=\int_\Omega |g_n|\,dR<\infty \qquad\text{for every }n\ge 1.
$$

Equivalence means that $R$ and $P$ have the same null sets. A bounded density means a bounded measurable function $h:\Omega\to[0,\infty)$ such that $R(A)=\int_A h\,dP$ for every $A\in\mathcal F$.

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Lower Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [One probability density makes each weighted random variable bounded](common-density-bounding-weighted-variables.md)
- [Equivalence of a finite measure and its weighting by an almost everywhere positive density](../../../../../MeasureTheory/absolute-continuity-densities/weighted-measure-support/with-density-reverse-ac-iff-positive.md)
- [Integrating against a measure with a density](../../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md)
- [Monotonicity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md)
- [Integral of a constant on a set](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)

## Sources

- B. Bouchard and M. Nutz, “Arbitrage and duality in nondominated discrete-time models”, *The Annals of Applied Probability* 25(2):823–859, 2015, [electronic reprint, arXiv:1305.6008v3](https://arxiv.org/abs/1305.6008v3), §1.1, p. 3, and §3.1, Lemma 3.2, p. 13. Immediately before the lemma they refer to their reference [20] (p. 37): C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B: Theory of Martingales*, North-Holland, 1982, Theorem VII.57, p. 246 (not read; unverified).
- For the density convention: Mathlib, [`MeasureTheory.Measure.withDensity`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/WithDensity.lean#L35-L44).
