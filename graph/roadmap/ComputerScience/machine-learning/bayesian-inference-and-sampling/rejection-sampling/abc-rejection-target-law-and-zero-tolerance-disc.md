# Rejection ABC returns the tolerance-conditioned posterior

Let $\mu$ be a prior probability measure on a standard Borel parameter
space and $P_\theta$ a probability kernel for simulated data.
Let $A_\varepsilon=\{x:d(S(x),s_{\rm obs})\le\varepsilon\}$ be measurable,
where $\varepsilon\ge0$ and the discrepancy from the observed summary
is measurable. Set $a_\varepsilon(\theta)=P_\theta(A_\varepsilon)$ and
assume $Z_\varepsilon=\int a_\varepsilon\,d\mu>0$.
Independently repeat prior draws and conditional simulations until the
first acceptance. That returned parameter has law

$$\pi_\varepsilon(d\theta)
 =Z_\varepsilon^{-1}a_\varepsilon(\theta)\mu(d\theta).$$

At infinite tolerance, when every simulated datum is accepted, this is
the prior. If $S$ takes countably many values, $d$ is a metric and
$\varepsilon=0$, it is exactly the posterior given
$S(X)=s_{\rm obs}$, provided that event has positive probability.
With a mere pseudometric, zero tolerance conditions on the entire
zero-distance class, not necessarily on one summary value.

For discrete data and a metric $d$, the zero-tolerance posterior also equals the full-data
posterior at an observation of positive evidence if $S$ is sufficient.
Here sufficiency means that, conditional on $S(X)$, the distribution of
$X$ is independent of the parameter; equivalently for this Bayesian
statement, $\theta$ and $X$ are conditionally independent given $S(X)$.
This condition is part of the claim, not a property of arbitrary summaries.

## Depends on

- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [One round of rejection ABC with a metric on summaries](abc-metric-summary-round.md) (metric case)

## Proof depends on

- [Mass of a rectangle under a measure and a kernel](../../../../Probability/foundations/conditional-expectation-and-conditioning/product-spaces-and-conditional-expectations/comp-prod-apply-prod.md)
- [Finite intersections for independent functions](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-meas-bi-inter.md)
- [Normalization of the geometric law](../../../../Probability/distributions/discrete/geometric-distribution/has-sum-geometric-trials-pmf.md)
- [First marginal of a measure composed with a Markov kernel](../../../../Biology/coalescent-theory/site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/measure-preserving-fst-comp-prod.md)
- [Bayes' rule for discrete observations](../bayes-rule/posterior-eq-bayes-posterior.md)

## Background

- [Probability that a round accepts](tsum-trial-true.md)

## Expansion

- Express acceptance with the parameter in a measurable set as a rectangle in the joint space of parameters and simulated data.
- Compute the probability of a given number of initial rejections followed by acceptance in that set.
- Sum over the first acceptance time to obtain almost-sure termination and the returned law, including the case when every draw is accepted.
- Identify the conditioning event at zero tolerance for metrics and pseudometrics, distinguishing positive evidence from a null event.
- Establish the full-data posterior identity for sufficient summaries of discrete data with a metric on summaries and show how it can fail without sufficiency.

## Sources

- M. A. Beaumont, W. Zhang and D. J. Balding, *Approximate Bayesian computation in population genetics*, Genetics 162 (2002), 2025–2035, <https://doi.org/10.1093/genetics/162.4.2025> (not read; unverified), bibliographic background only.
- M. Sunnåker, A. G. Busetto, E. Numminen, J. Corander, M. Foll and C. Dessimoz, [*Approximate Bayesian Computation*](https://doi.org/10.1371/journal.pcbi.1002803), PLOS Computational Biology 9(1) (2013), e1002803, Method, [the test on summaries](https://journals.plos.org/ploscompbiol/article?id=10.1371/journal.pcbi.1002803#s3c), and Pitfalls and Remedies, [the first paragraph on posterior approximation](https://journals.plos.org/ploscompbiol/article?id=10.1371/journal.pcbi.1002803#s6a) (conditioning on acceptance and the case of accepting every proposal).
