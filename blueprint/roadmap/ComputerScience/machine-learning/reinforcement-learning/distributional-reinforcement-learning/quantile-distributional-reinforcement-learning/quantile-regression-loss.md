# Quantile regression loss

For a quantile $\tau \in [0, 1]$ let
$\rho_\tau(u) = u\,(\tau - \delta_{\{u < 0\}})$ for $u \in \mathbb{R}$, where
$\delta_{\{u < 0\}}$ is $1$ if $u < 0$ and $0$ otherwise. For a probability distribution $Z$ on
$\mathbb{R}$ and $\theta \in \mathbb{R}$, the quantile regression loss is the Bochner integral
$\mathcal{L}^\tau_{\mathrm{QR}}(\theta) = \int \rho_\tau(z - \theta)\,dZ(z)$, which is $0$ when
$z \mapsto \rho_\tau(z - \theta)$ is not $Z$-integrable. When $Z$ has finite first moment,
$\mathbb{E}_{\hat Z \sim Z}[\lvert \hat Z \rvert] < \infty$, that function is $Z$-integrable and
$\mathcal{L}^\tau_{\mathrm{QR}}(\theta) = \mathbb{E}_{\hat Z \sim Z}[\rho_\tau(\hat Z - \theta)]$.

## Remarks

The source's claims beyond the statement above. Dabney, Rowland, Bellemare and Munos define, "for quantile $\tau \in [0, 1]$" and "a distribution $Z$", the quantile regression loss "$\mathcal{L}^\tau_{\mathrm{QR}}(\theta) := \mathbb{E}_{\hat Z \sim Z}[\rho_\tau(\hat Z - \theta)]$, where $\rho_\tau(u) = u(\tau - \delta_{\{u<0\}}), \forall u \in \mathbb{R}$. (8)" (p. 2895).

## Sources

- W. Dabney, M. Rowland, M. G. Bellemare, R. Munos, *Distributional Reinforcement Learning With Quantile Regression*, Proceedings of the Thirty-Second AAAI Conference on Artificial Intelligence (AAAI 2018), vol. 32, no. 1, pp. 2892–2901, doi:10.1609/aaai.v32i1.11791: Equation (8) (p. 2895); also arXiv:1710.10044v1, Equation (8).
