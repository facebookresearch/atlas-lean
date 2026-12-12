# Conditional law of the generating parameter and posterior draws

Let $(\theta_0,Y)$ have a joint probability law on standard Borel parameter and data spaces $\Theta$ and $\mathcal Y$. Let $K_y$ be a regular conditional law of $\theta_0$ given $Y=y$. Fix an integer $L\ge 0$. Given $(\theta_0,Y)$, draw $\theta_1,\ldots,\theta_L$ independently from $K_Y$. For almost every $y$ under the law of $Y$, the entire parameter sample has conditional law

$$
\mathcal L(\theta_0,\theta_1,\ldots,\theta_L\mid Y=y)=K_y^{\otimes(L+1)}.
$$

For $L=0$ the sample consists only of the generating parameter. Here $K_y^{\otimes(L+1)}$ denotes the [finite product measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/Pi.lean#L210 "MeasureTheory.Measure.pi").

## Depends on

- [Regular conditional distribution in kernel form](../../../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Proof depends on

- [Joint law of independent random variables](../../../../../Probability/foundations/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Tower property for the nested conditioning fields](../../../../../Probability/foundations/conditional-expectation/tower-property/tower-property.md)

## Sources

- O. Kallenberg, [*Foundations of Modern Probability*](https://doi.org/10.1007/b98838), 1st ed. (1997), Chapter 5, Theorems 5.3–5.4 (almost-everywhere uniqueness of a regular conditional law on a Borel space and disintegration) and Proposition 5.6 (conditional independence when further conditioning leaves a conditional law unchanged). Here the law of the resampled block given $(\theta_0,Y)$ depends only on $Y$.

- M. Modrák et al., [*Simulation-Based Calibration Checking for Bayesian Computation: The Choice of Test Quantities Shapes Sensitivity*](https://doi.org/10.1214/23-BA1404), *Bayesian Analysis* 20 (2025), §1.1, equations (2)–(4): the joint factorization for the generating parameter and a posterior draw, and the posterior sampling experiment.
- S. Talts et al., [*Validating Bayesian Inference Algorithms with Simulation-Based Calibration*](https://arxiv.org/abs/1804.06788v2), §4.1, equation (2), and Appendix B (independent posterior draws given the data).
