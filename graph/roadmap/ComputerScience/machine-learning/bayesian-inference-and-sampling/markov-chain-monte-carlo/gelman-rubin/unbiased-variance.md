# Unbiasedness of the Gelman–Rubin variance estimate under stationarity

Let $m,n\ge 2$ be integers. On a probability space let the $m$ rows $(X_{i1},\ldots,X_{in})$, $1\le i\le m$, be independent random vectors with the same law on $\mathbb R^n$ with its product Borel σ-algebra. Assume strong stationarity in the sense of Gelman and Rubin: every $X_{ij}$ has the target law, with finite mean $\mu$ and finite variance $\sigma^2=\mathbb E[(X_{ij}-\mu)^2]$. The entries within a row need not be independent.

Then the Gelman–Rubin variance estimate $\widehat\sigma^2$ computed from these rows satisfies

$$\mathbb E[\widehat\sigma^2]=\sigma^2.$$

The expectation is over repeated simulations with the target and simulation parameters fixed.

## Depends on

- [Gelman–Rubin variance estimate](variance-estimate.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Product σ-algebra of a family of measurable spaces](../../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Sum of squared deviations about a point](../../../../../Probability/statistical-estimation/bias-and-mean-squared-error-of-estimators/sample-mean-sample-variance-and-sampling-distrib/sum-sq-sub-eq-sum-sq-sub-sample-mean-add.md)
- [Expectation of an empirical average under common marginals](../../../../../Probability/statistical-estimation/bias-and-mean-squared-error-of-estimators/sample-mean-sample-variance-and-sampling-distrib/integral-empirical-mean-of-common-margin.md)
- [Measurable functions of independent random variables are independent](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md)
- [Unbiasedness of the sample variance of an i.i.d. sample](../../../../../Probability/statistical-estimation/bias-and-mean-squared-error-of-estimators/sample-mean-sample-variance-and-sampling-distrib/integral-sample-variance-of-iid-fin.md)
- [Additivity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)

## Sources

- A. Gelman and D. B. Rubin, [*Inference from Iterative Simulation Using Multiple Sequences*](https://sites.stat.columbia.edu/gelman/research/published/itsim.pdf), Statistical Science 7 (1992), 457–472 (published article, Gelman’s Columbia copy), §§3.1–3.2, p. 462 for independent replications and strong stationarity; §3.3, p. 463, (9)–(10) and the conclusion immediately below for unbiasedness; §3.6, p. 464, derivation of (19) for the distribution-free calculation.
