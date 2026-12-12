# Maximum-likelihood combination of independent Gaussian cues

Two sensory cues can estimate the same physical property with different reliability.

**Theorem.** On a probability space $(\Omega,\mathcal F,P)$, let $S \in \mathbb{R}$ be an environmental property and let $n \ge 1$ cues give estimates $\hat S_i = S + \varepsilon_i$ for $i = 1, \dots, n$, where the errors are almost-everywhere measurable, $\varepsilon_1, \dots, \varepsilon_n$ are independent with $\varepsilon_i \sim N(0, \sigma_i^2)$, and $\sigma_i > 0$. Put

$$
w_i = \frac{1/\sigma_i^2}{\sum_{j=1}^{n} 1/\sigma_j^2}, \qquad \hat S = \sum_{i=1}^{n} w_i \hat S_i .
$$

Then:

1. For every outcome $\omega$, $\hat S(\omega)$ is the unique maximizer over the real candidate parameter $s$ of the likelihood of $(\hat S_1(\omega), \dots, \hat S_n(\omega))$, defined by

    $$
    L_\omega(s)=\prod_{i=1}^n
    \frac{1}{\sqrt{2\pi\sigma_i^2}}
    \exp\!\left(-\frac{(\hat S_i(\omega)-s)^2}{2\sigma_i^2}\right).
    $$

2. $\hat S$ is unbiased and normal, with variance $\sigma^2 = \bigl(\sum_{i=1}^{n} 1/\sigma_i^2\bigr)^{-1}$, so $\sigma^2 < \sigma_i^2$ for every cue $i$ when $n \ge 2$; when $n=2$, for the two distinct cues $V$ and $H$,

    $$
    \sigma_{VH}^2 = \frac{\sigma_V^2 \sigma_H^2}{\sigma_V^2 + \sigma_H^2}.
    $$

3. Every real coefficient vector $(a_i)$ with $\sum_i a_i = 1$ produces an unbiased linear estimate $\sum_i a_i \hat S_i$, and among all these estimates, $\hat S$ has the smallest variance.

## Expansion

Proof prerequisites:

- [Minimum variance of inverse-variance weighting](../../../../../../Probability/hypothesis-testing/meta-analysis/variance-inverse-variance-le.md) for the variance comparison.
- [Two-interval Gaussian discrimination](two-alternative-forced-choice-proportion-correct.md) for the threshold interpretation.

## Sources

- M. O. Ernst and M. S. Banks, "Humans integrate visual and haptic information in a statistically optimal fashion", *Nature* 415 (2002), 429–433: Equation 1 (cue estimates), Equation 2 (maximum-likelihood estimate with normalized reciprocal-variance weights, for independent Gaussian noises and a uniform prior) and Equation 3 (combined visual–haptic variance), pp. 429–430; the lowest-variance property and the discrimination threshold at the 84% point as $\sqrt{2}$ times the estimator's standard deviation, p. 430.

- [Source text or publication record](https://doi.org/10.1038/415429a).
