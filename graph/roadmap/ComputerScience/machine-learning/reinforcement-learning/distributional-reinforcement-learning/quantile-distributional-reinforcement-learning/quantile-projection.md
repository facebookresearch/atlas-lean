# Quantile projection

Let $N \ge 1$ be an integer, let $\tau_i = i/N$ for $i = 0, \dots, N$, and let $\hat\tau_i = (\tau_{i-1} + \tau_i)/2$ for $1 \le i \le N$ be the quantile midpoints. A quantile distribution with $N$ quantiles is a uniform probability distribution $\frac1N \sum_{i=1}^N \delta_{\theta_i}$ on $N$ Diracs, at $\theta_1, \dots, \theta_N \in \mathbb{R}$. For a [probability distribution](../../../../../Probability/foundations/probability-measures/is-probability-measure.md) $Y$ on $\mathbb{R}$ with bounded first moment and [inverse cumulative distribution function](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md) $F_Y^{-1}$, the quantile projection of $Y$ is the quantile distribution

$$\Pi_{W_1} Y = \frac1N \sum_{i=1}^N \delta_{F_Y^{-1}(\hat\tau_i)}.$$

Applied to a [value distribution](../return-distributions-and-policy-evaluation/return-distribution-function.md) $Z$, which assigns a probability distribution $Z(x, a)$ on $\mathbb{R}$ to every state–action pair, $\Pi_{W_1}$ gives the projection $\Pi_{W_1} Z(x, a)$ of each $Z(x, a)$.

## Remarks

*The source.* Dabney, Rowland, Bellemare and Munos (p. 2894). They define the projection as an arg min (p. 2895). Their Lemma 2 (p. 2895). Their inverse c.d.f. (p. 2893).

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Quantile function of a real measure](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Return-distribution function](../return-distributions-and-policy-evaluation/return-distribution-function.md)

## Proof depends on

None.

## Sources

- W. Dabney, M. Rowland, M. G. Bellemare, R. Munos, *Distributional Reinforcement Learning With Quantile Regression*, Proceedings of the Thirty-Second AAAI Conference on Artificial Intelligence (AAAI 2018), vol. 32, no. 1, pp. 2892–2901, doi:10.1609/aaai.v32i1.11791; also arXiv:1710.10044v1.
