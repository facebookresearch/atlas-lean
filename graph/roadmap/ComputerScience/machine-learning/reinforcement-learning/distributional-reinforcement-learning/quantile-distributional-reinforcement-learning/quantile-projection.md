# Quantile projection

Let $N \ge 1$ be an integer, let $\tau_i = i/N$ for $i = 0, \dots, N$, and let $\hat\tau_i = (\tau_{i-1} + \tau_i)/2 = \frac{2i - 1}{2N}$ for $1 \le i \le N$ be the quantile midpoints, each in $(0, 1)$. A quantile distribution with $N$ atoms $\theta_1, \dots, \theta_N \in \mathbb{R}$, not necessarily distinct, is the uniform probability distribution $\frac1N \sum_{i=1}^N \delta_{\theta_i}$. For a Borel [probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md) $\nu$ on $\mathbb{R}$ with distribution function $F_\nu$ and [quantile function](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md) $F_\nu^{-1}(u) = \inf\{x \in \mathbb{R} : u \le F_\nu(x)\}$ for $u \in (0, 1)$, the quantile projection of $\nu$ is the quantile distribution

$$\Pi_{W_1} \nu = \frac1N \sum_{i=1}^N \delta_{F_\nu^{-1}(\hat\tau_i)}.$$

No moment condition on $\nu$ is needed. The source projects distributions with bounded first moment, a special case.

## Remarks

*The source.* Dabney, Rowland, Bellemare and Munos (p. 2894). They define the projection as an arg min (p. 2895). Their Lemma 2 (p. 2895). Their inverse c.d.f. (p. 2893).

## Sources

- W. Dabney, M. Rowland, M. G. Bellemare, R. Munos, *Distributional Reinforcement Learning With Quantile Regression*, Proceedings of the Thirty-Second AAAI Conference on Artificial Intelligence (AAAI 2018), vol. 32, no. 1, pp. 2892–2901, doi:10.1609/aaai.v32i1.11791; also arXiv:1710.10044v1.
