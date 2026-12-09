# Quantile regression loss

For a quantile $\tau \in [0, 1]$ let

$$\rho_\tau(u) = u\bigl(\tau - \delta_{\{u < 0\}}\bigr) \qquad (u \in \mathbb{R}),$$

where $\delta_{\{u < 0\}}$ is $1$ if $u < 0$ and $0$ otherwise. For a [probability distribution](../../../../../Probability/foundations/probability-measures/is-probability-measure.md) $Z$ on $\mathbb{R}$ with finite first moment, $\mathbb{E}_{\hat Z \sim Z}\bigl[\lvert \hat Z \rvert\bigr] < \infty$, and $\theta \in \mathbb{R}$, the quantile regression loss is

$$\mathcal{L}^\tau_{\mathrm{QR}}(\theta) = \mathbb{E}_{\hat Z \sim Z}\bigl[\rho_\tau(\hat Z - \theta)\bigr].$$

## Remarks

*The source.* Dabney, Rowland, Bellemare and Munos define, "for quantile $\tau \in [0, 1]$" and "a distribution $Z$", the quantile regression loss "$\mathcal{L}^\tau_{\mathrm{QR}}(\theta) := \mathbb{E}_{\hat Z \sim Z}[\rho_\tau(\hat Z - \theta)]$, where $\rho_\tau(u) = u(\tau - \delta_{\{u<0\}}), \forall u \in \mathbb{R}$. (8)" (p. 2895).

## Depends on

- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Sources

- W. Dabney, M. Rowland, M. G. Bellemare, R. Munos, *Distributional Reinforcement Learning With Quantile Regression*, Proceedings of the Thirty-Second AAAI Conference on Artificial Intelligence (AAAI 2018), vol. 32, no. 1, pp. 2892–2901, doi:10.1609/aaai.v32i1.11791: Equation (8) (p. 2895); also arXiv:1710.10044v1, Equation (8).
