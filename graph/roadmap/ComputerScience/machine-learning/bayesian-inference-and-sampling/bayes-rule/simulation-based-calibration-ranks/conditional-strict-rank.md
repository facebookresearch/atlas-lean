# Conditional uniformity of the strict rank

Let $(\theta_0,Y)$ have a joint probability law on standard Borel parameter and data spaces. Write $K_y$ for a regular conditional law of $\theta_0$ given $Y=y$. Fix an integer $L\ge 0$ and, given $(\theta_0,Y)$, draw $\theta_1,\ldots,\theta_L$ independently from $K_Y$. Let $f$ be a measurable real-valued score on the parameter space. Assume that for almost every $y$ under the law of $Y$ the score law $f_\#K_y$ gives mass zero to every singleton.

Let $R=\#\{1\le j\le L:f(\theta_j)<f(\theta_0)\}$. For every integer $0\le k\le L$,

$$
\Pr(R=k\mid Y)=\frac{1}{L+1}\quad\text{almost surely}.
$$

## Depends on

- [Regular conditional distribution in kernel form](../../../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Strict rank count](../../../../../Probability/hypothesis-testing/split-conformal-prediction/rank-count.md)

## Proof depends on

- [Conditional law of the generating parameter and posterior draws](posterior-sample-law.md)
- [Uniform strict rank count of an independent sample from an atomless law](../../../../../Probability/nonparametric-survival/distribution-freeness-of-ranks/measure-rank-count-lt-eq.md)

## Sources

- Pinned Mathlib definitions: the [pushforward measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Map.lean#L95 "MeasureTheory.Measure.map") and the [null-singleton condition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Typeclasses/NullSingletonClass.lean#L28 "MeasureTheory.NullSingletonClass").

- M. Modrák et al., [*Simulation-Based Calibration Checking for Bayesian Computation: The Choice of Test Quantities Shapes Sensitivity*](https://doi.org/10.1214/23-BA1404), *Bayesian Analysis* 20 (2025), §§1.1–1.2 (the strict rank in the absence of ties) and §3.1, Theorems 3(1) and 4 (uniformity at fixed data).
- J.-M. Dufour, [*Monte Carlo tests with nuisance parameters*](https://doi.org/10.1016/j.jeconom.2005.06.007), *Journal of Econometrics* 133 (2006), Lemma 2.1 (uniform ranks under exchangeability and zero tie probability).
