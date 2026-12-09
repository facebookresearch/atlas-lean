# Quantile midpoints minimize the 1-Wasserstein error on an interval

Let $F$ be the cumulative distribution function of a [probability distribution](../../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathbb{R}$ with bounded first moment, let $F^{-1}$ be its [inverse](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md), the quantile function, and let $\tau, \tau' \in [0, 1]$ with $\tau < \tau'$. Then $F^{-1}((\tau + \tau')/2)$ is a minimizer over $\theta \in \mathbb{R}$ of

$$\int_\tau^{\tau'} \bigl|F^{-1}(\omega) - \theta\bigr| \, d\omega,$$

and if $F^{-1}$ is continuous at $(\tau + \tau')/2$, then $F^{-1}((\tau + \tau')/2)$ is the unique minimizer. If $F$ is continuous, the set of $\theta \in \mathbb{R}$ minimizing this integral is $\{\theta \in \mathbb{R} : F(\theta) = (\tau + \tau')/2\}$.

## Remarks

*The source.* Dabney, Rowland, Bellemare and Munos state, in their Lemma 2: "In particular, if $F^{-1}$ is the inverse CDF, then $F^{-1}((\tau + \tau')/2)$ is always a valid minimizer, and if $F^{-1}$ is continuous at $(\tau + \tau')/2$, then $F^{-1}((\tau + \tau')/2)$ is the unique minimizer." (p. 2895; proof in the appendix, p. 2900).

## Depends on

- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Quantile function of a real measure](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)

## Proof depends on

- [Quantile function of a real measure](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)

## Sources

- W. Dabney, M. Rowland, M. G. Bellemare, R. Munos, *Distributional Reinforcement Learning With Quantile Regression*, Proceedings of the Thirty-Second AAAI Conference on Artificial Intelligence (AAAI 2018), vol. 32, no. 1, pp. 2892–2901, doi:10.1609/aaai.v32i1.11791; also arXiv:1710.10044v1.
