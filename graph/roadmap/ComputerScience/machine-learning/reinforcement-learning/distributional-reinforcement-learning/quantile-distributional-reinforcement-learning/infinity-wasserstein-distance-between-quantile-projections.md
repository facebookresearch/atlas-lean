# The ∞-Wasserstein distance between two quantile projections

Let $N \ge 1$ be an integer, let $\nu_1$ and $\nu_2$ be [probability distributions](../../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathbb{R}$ with bounded first moment, with [inverse cumulative distribution functions](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md) $F_{\nu_1}^{-1}$ and $F_{\nu_2}^{-1}$, let $\Pi_{W_1}$ be the [quantile projection](quantile-projection.md) with $N$ quantiles, and let $d_\infty$ be the $\infty$-Wasserstein distance of the [maximal $\infty$-Wasserstein distance](../return-distributions-and-policy-evaluation/maximal-infinity-wasserstein-distance.md) page. Then

$$d_\infty(\Pi_{W_1} \nu_1, \Pi_{W_1} \nu_2) = \max_{i = 1, \dots, N} \Bigl\lvert F_{\nu_1}^{-1}\Bigl(\frac{2i - 1}{2N}\Bigr) - F_{\nu_2}^{-1}\Bigl(\frac{2i - 1}{2N}\Bigr) \Bigr\rvert.$$

## Remarks

*The source.* Dabney, Rowland, Bellemare and Munos state: "Lemma 4. For any two probability distributions $\nu_1, \nu_2$ over the real numbers, and the Wasserstein projection operator $\Pi_{W_1}$ that projects distributions onto support of size $n$, we have that $d_\infty(\Pi_{W_1} \nu_1, \Pi_{W_1} \nu_2) = \max_{i = 1, \dots, n} \bigl|F_{\nu_1}^{-1}\bigl(\frac{2i - 1}{2n}\bigr) - F_{\nu_2}^{-1}\bigl(\frac{2i - 1}{2n}\bigr)\bigr|$." (supporting results of the appendix, p. 2901).

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Quantile function of a real measure](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Quantile projection](quantile-projection.md)
- [Maximal ∞-Wasserstein distance](../return-distributions-and-policy-evaluation/maximal-infinity-wasserstein-distance.md)

## Proof depends on

- [Quantile projection](quantile-projection.md)
- [The ∞-Wasserstein distance between two empirical measures on the line](../return-distributions-and-policy-evaluation/infinity-wasserstein-distance-between-empirical-measures.md)
- [Quantile function of a real measure](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Maximal ∞-Wasserstein distance](../return-distributions-and-policy-evaluation/maximal-infinity-wasserstein-distance.md)

## Sources

- W. Dabney, M. Rowland, M. G. Bellemare, R. Munos, *Distributional Reinforcement Learning With Quantile Regression*, Proceedings of the Thirty-Second AAAI Conference on Artificial Intelligence (AAAI 2018), vol. 32, no. 1, pp. 2892–2901, doi:10.1609/aaai.v32i1.11791: appendix, supporting results, Lemma 4 and its proof (p. 2901).
