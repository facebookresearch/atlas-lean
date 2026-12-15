# Quantile projection

Let $N \ge 1$ be an integer, let $\tau_i = i/N$ for $i = 0, \dots, N$, and let $\hat\tau_i = (\tau_{i-1} + \tau_i)/2 = \frac{2i - 1}{2N}$ for $1 \le i \le N$ be the quantile midpoints, each in $(0, 1)$. A quantile distribution with $N$ atoms $\theta_1, \dots, \theta_N \in \mathbb{R}$, not necessarily distinct, is the uniform probability distribution $\frac1N \sum_{i=1}^N \delta_{\theta_i}$. For a Borel [probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md) $\nu$ on $\mathbb{R}$ with distribution function $F_\nu$ and [quantile function](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md) $F_\nu^{-1}(u) = \inf\{x \in \mathbb{R} : u \le F_\nu(x)\}$ for $u \in (0, 1)$, the quantile projection of $\nu$ is the quantile distribution

$$\Pi_{W_1} \nu = \frac1N \sum_{i=1}^N \delta_{F_\nu^{-1}(\hat\tau_i)}.$$

No moment condition on $\nu$ is needed. The source projects distributions with bounded first moment, a special case.

## Remarks

The source's claims beyond the statement above. Dabney, Rowland, Bellemare and Munos define the projection as a minimizer, "$\Pi_{W_1} Z := \arg\min_{Z_\theta \in \mathcal{Z}_Q} W_1(Z, Z_\theta)$" (p. 2895), and identify its atoms, for "a distribution with bounded first moment" $Y$, by their Lemma 2 as "$\theta_i = F_Y^{-1}(\hat\tau_i)$" (p. 2895). In the proof of their Lemma 4 they use the formula "$\Pi_{W_1} \nu_k = \sum_{i=1}^n \frac1n \delta_{F_{\nu_k}^{-1}(\frac{2i-1}{2n})}$" (p. 2901). For value distributions they write: "Let $\Pi_{W_1}$ be the quantile projection defined as above, and when applied to value distributions gives the projection for each state-value distribution." (Proposition 2, p. 2896).

## Sources

- W. Dabney, M. Rowland, M. G. Bellemare, R. Munos, *Distributional Reinforcement Learning With Quantile Regression*, Proceedings of the Thirty-Second AAAI Conference on Artificial Intelligence (AAAI 2018), vol. 32, no. 1, pp. 2892–2901, doi:10.1609/aaai.v32i1.11791; also arXiv:1710.10044v1.
