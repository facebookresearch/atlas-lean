# Simulation-based calibration ranks

Simulation-based calibration compares the parameter that generated a data set with independent draws from its exact posterior. After conditioning on the data, the generating parameter and the posterior draws have the same law. What happens to their ranks depends on how equal scores are ordered.

## The Bayesian experiment

- [Conditional law of the generating parameter and posterior draws](posterior-sample-law.md)
- [Conditional uniformity of the strict rank](conditional-strict-rank.md)
- [Conditional uniformity of the randomized rank](conditional-randomized-rank.md)

## Ranking a finite sample

- [Uniform rank of a tie-free exchangeable sample](exchangeable-strict-rank.md)
- [Randomized rank with independent uniform keys](randomized-rank.md)
- [Uniform randomized rank of an exchangeable sample](exchangeable-randomized-rank.md)

Talts et al. (§4.1, Theorem 1) describe the strict rank for “any one-dimensional random variable” as uniform. Modrák et al. (§1.2) distinguish the strict count from a rank chosen uniformly among tied positions. For the strict count the relevant no-ties condition is on the score **given the data**. With random tie breaking, the score distribution may have atoms. In either case the conditional uniform law gives the same uniform law when averaged over the data.

A flat rank histogram for a single parameter-only score does not certify a sampler: Modrák et al. (§3.4) note that even a program that draws from the prior and ignores the data can pass such checks. Talts et al. (§5.1) discuss a different issue: autocorrelation among posterior draws changes the rank distribution.

## Sources

- S. Talts et al., [*Validating Bayesian Inference Algorithms with Simulation-Based Calibration*](https://arxiv.org/abs/1804.06788v2), §§4.1 and 5.1, Appendix B.
- M. Modrák et al., [*Simulation-Based Calibration Checking for Bayesian Computation: The Choice of Test Quantities Shapes Sensitivity*](https://doi.org/10.1214/23-BA1404), *Bayesian Analysis* 20 (2025), 461–488, §§1.1–1.2, 3.1 and 3.4.
- J.-M. Dufour, [*Monte Carlo tests with nuisance parameters: A general approach to finite-sample inference and nonstandard asymptotics*](https://doi.org/10.1016/j.jeconom.2005.06.007), *Journal of Econometrics* 133 (2006), 443–477, §§2.1–2.2.
