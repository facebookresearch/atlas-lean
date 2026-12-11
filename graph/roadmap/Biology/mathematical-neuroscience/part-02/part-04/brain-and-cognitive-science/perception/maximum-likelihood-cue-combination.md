# Maximum-likelihood combination of independent Gaussian cues

Two sensory cues can estimate the same physical property with different reliability. Under independent Gaussian noise, cue weights predict both the perceptual shift in a cue conflict and the discrimination threshold.

**Theorem.** Let $S \in \mathbb{R}$ be an environmental property and let $n \ge 1$ cues give estimates $\hat S_i = S + \varepsilon_i$ for $i = 1, \dots, n$, where $\varepsilon_1, \dots, \varepsilon_n$ are independent with $\varepsilon_i \sim N(0, \sigma_i^2)$ and $\sigma_i > 0$. Put

$$
w_i = \frac{1/\sigma_i^2}{\sum_{j=1}^{n} 1/\sigma_j^2}, \qquad \hat S = \sum_{i=1}^{n} w_i \hat S_i .
$$

Then:

1. $\hat S$ is the unique maximizer over $S$ of the likelihood of $(\hat S_1, \dots, \hat S_n)$.
2. $\hat S$ is unbiased and normal, with variance $\sigma^2 = \bigl(\sum_{i=1}^{n} 1/\sigma_i^2\bigr)^{-1}$, so $\sigma^2 < \min_i \sigma_i^2$ when $n \ge 2$; for two cues $V$ and $H$,

    $$
    \sigma_{VH}^2 = \frac{\sigma_V^2 \sigma_H^2}{\sigma_V^2 + \sigma_H^2}.
    $$

3. Among all unbiased linear estimates $\sum_i a_i \hat S_i$ (that is, with $\sum_i a_i = 1$), $\hat S$ has the smallest variance.

## Derivation

Up to a constant, the log-likelihood is $-\tfrac{1}{2} \sum_i (\hat S_i - S)^2 / \sigma_i^2$, a strictly concave quadratic in $S$; setting its derivative $\sum_i (\hat S_i - S)/\sigma_i^2$ to zero gives $S = \hat S$. Since the weights sum to one, $\hat S = S + \sum_i w_i \varepsilon_i$, which is normal with mean $S$ and variance

$$
\sum_i w_i^2 \sigma_i^2 = \frac{\sum_i 1/\sigma_i^2}{\bigl(\sum_j 1/\sigma_j^2\bigr)^2} = \Bigl(\sum_j 1/\sigma_j^2\Bigr)^{-1}.
$$

For any $a$ with $\sum_i a_i = 1$, the Cauchy–Schwarz inequality gives

$$
1 = \Bigl(\sum_i (a_i \sigma_i)(1/\sigma_i)\Bigr)^2 \le \Bigl(\sum_i a_i^2 \sigma_i^2\Bigr)\Bigl(\sum_i 1/\sigma_i^2\Bigr),
$$

so $\operatorname{Var}\bigl(\sum_i a_i \hat S_i\bigr) \ge \sigma^2$, with equality exactly when $a_i \propto 1/\sigma_i^2$, that is, $a = w$.

## Example

If vision and touch estimate an object's height with $\sigma_V = 1$ and $\sigma_H = 2$ (in the same units), then $w_V = 0.8$, $w_H = 0.2$ and $\sigma_{VH}^2 = 0.8$, below the visual variance $1$. If the two cues are put in conflict, the combined estimate lies four-fifths of the way toward the visual value: vision dominates because it is more reliable, and adding noise to the visual cue shifts the weight toward touch. In a two-interval discrimination task in which each interval's estimate has standard deviation $\sigma$, with independent Gaussian errors and a larger-observation decision, the stimulus difference judged correctly $\Phi(1)\approx 84.13\%$ of the time is $\sqrt{2}\,\sigma$, so the predicted combined threshold is $\sqrt{2}\,\sigma_{VH}$.

## Depends on

None.

## Proof depends on

- [Minimum variance of inverse-variance weighting](../../../../../../Probability/hypothesis-testing/meta-analysis/variance-inverse-variance-le.md) for the variance comparison.
- [Two-interval Gaussian discrimination](two-alternative-forced-choice-proportion-correct.md) for the threshold interpretation.

## Sources

- M. O. Ernst and M. S. Banks, "Humans integrate visual and haptic information in a statistically optimal fashion", *Nature* 415 (2002), 429–433: Equation 1 (cue estimates), Equation 2 (maximum-likelihood estimate with normalized reciprocal-variance weights, for independent Gaussian noises and a uniform prior) and Equation 3 (combined visual–haptic variance), pp. 429–430; the lowest-variance property and the discrimination threshold at the 84% point as $\sqrt{2}$ times the estimator's standard deviation, p. 430.

- [Source text or publication record](https://doi.org/10.1038/415429a).
