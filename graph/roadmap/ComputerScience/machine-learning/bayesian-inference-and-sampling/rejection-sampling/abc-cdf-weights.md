# Rejection ABC weights from a difference of distribution function values

Let $Y$ be a real summary with Lebesgue density $p_\theta$ under $P_\theta$,
where $\theta\in\mathbb R$, and write $F_\theta(t)=P_\theta(Y\le t)$
for $t\in\mathbb R$.
For an observation $s\in\mathbb R$ and a tolerance $h>0$, rejection
approximate Bayesian computation (ABC) accepts when $|Y-s|\le h$.
With the uniform kernel $K_h(u)=\mathbf 1_{\{|u|\le h\}}/(2h)$,
the ABC likelihood is

$$
\int_{\mathbb R} K_h(|y-s|)p_\theta(y)\,dy
=\frac{P_\theta(|Y-s|\le h)}{2h}
=\frac{F_\theta(s+h)-F_\theta(s-h)}{2h}.
$$

For a prior density $\pi$ on $\mathbb R$, suppose that the summary laws
form a probability kernel in $\theta$ and that the prior probability of
acceptance $\int_{\mathbb R}P_\theta(|Y-s|\le h)\pi(\theta)\,d\theta$ is
positive. The rejection ABC posterior density at $\theta$ is proportional
to $\pi(\theta)[F_\theta(s+h)-F_\theta(s-h)]/(2h)$, with the constant
chosen to give integral one.

## Depends on

- [Normalized density family](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/normalized-density-family.md)
- [Rejection ABC returns the tolerance-conditioned posterior](abc-rejection-target-law-and-zero-tolerance-disc.md)

## Proof depends on

- [Mass of a half-open interval via the cdf](../../../../Probability/distributions/distribution-functions/cumulative-distribution-function/measure-ioc-eq-of-real-cdf.md)
- [Measure singleton and continuous cdf](../../../../Probability/distributions/distribution-functions/probability-density-functions/measure-singleton-and-continuous-cdf.md)

## Sources

- S. A. Sisson, Y. Fan and M. A. Beaumont, *Overview of Approximate Bayesian Computation*, [arXiv:1802.09720v1](https://arxiv.org/pdf/1802.09720v1) (2018), §6, Table 5 and (7), pp. 17 and 20 (kernel and likelihood); §6.1, Example 1, (12), pp. 22–23 (interval weight and posterior); §7.1, (13), p. 31 (summary in place of data). This is the authors' version of [*Overview of ABC*](https://doi.org/10.1201/9781315117195-1), *Handbook of Approximate Bayesian Computation*, Chapman and Hall/CRC (2018), chapter 1 (not read; unverified).
