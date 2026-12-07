# Unnormalized self-attention as a spherical Wasserstein-2 gradient flow

For identity-value projections, the mean-field continuity equation of unnormalized self-attention is the spherical Wasserstein-2 gradient ascent flow of the interaction energy $\mathcal{E}_\beta$, along which $\mathcal{E}_\beta(\mu_t)$ increases monotonically.

Let $d \ge 2$ and $\beta \ge 0$. Consider a weak solution $t \mapsto \mu_t \in \mathcal{P}(\mathbb{S}^{d-1})$ of the unnormalized self-attention continuity equation $\partial_t \mu_t + \operatorname{div}_{\mathbb{S}^{d-1}}(\mu_t \mathcal{X}_{\mathrm{USA}}[\mu_t]) = 0$ on $[0, T]$.

Then:

1. **Gradient-flow representation.** For every $\mu \in \mathcal{P}(\mathbb{S}^{d-1})$ and $x \in \mathbb{S}^{d-1}$, the first variation of $\mathcal{E}_\beta$ at $\mu$ is $\frac{\delta \mathcal{E}_\beta}{\delta \mu}[\mu](x) = \frac{1}{\beta} \int_{\mathbb{S}^{d-1}} e^{\beta \langle x, y \rangle}\, d\mu(y)$ (for $\beta > 0$, and $\int_{\mathbb{S}^{d-1}} \langle x, y \rangle\, d\mu(y)$ for $\beta = 0$), whose Riemannian gradient on $\mathbb{S}^{d-1}$ equals the USA velocity field:

$$
\nabla_{\mathbb{S}^{d-1}} \frac{\delta \mathcal{E}_\beta}{\delta \mu}[\mu](x) = \mathbf{P}_{x^\perp}\!\left(\int_{\mathbb{S}^{d-1}} e^{\beta \langle x, y \rangle}\, y\, d\mu(y)\right) = \mathcal{X}_{\mathrm{USA}}[\mu](x).
$$

Hence the USA continuity equation is the gradient ascent flow of $\mathcal{E}_\beta$ in the Otto / Wasserstein-$2$ metric space $(\mathcal{P}(\mathbb{S}^{d-1}), W_2)$.

2. **Energy monotonicity.** Along every solution $\mu_t$, the interaction energy is absolutely continuous in $t$ and satisfies the exact energy identity

$$
\frac{d}{dt} \mathcal{E}_\beta(\mu_t) = \int_{\mathbb{S}^{d-1}} \|\mathcal{X}_{\mathrm{USA}}[\mu_t](x)\|_2^2\, d\mu_t(x) \ge 0,
$$

with equality if and only if $\mathcal{X}_{\mathrm{USA}}[\mu_t](x) = 0$ for $\mu_t$-almost every $x \in \mathbb{S}^{d-1}$.

## Depends on

- [Spherical self-attention interaction energy](spherical-attention-interaction-energy.md)
- [Mean-field continuity equation for self-attention](self-attention-continuity-equation.md)
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Proof depends on

- [Spherical self-attention interaction energy](spherical-attention-interaction-energy.md)
- [Mean-field continuity equation for self-attention](self-attention-continuity-equation.md)

## Background

- [The functional decreases along the JKO scheme](../../../../MeasureTheory/optimal-transport/wasserstein-gradient-flows-and-the-jko-scheme/minimizing-movements/antitone.md): discrete energy monotonicity for Wasserstein minimizing movements
- [Convergence of the JKO scheme to the Fokker–Planck equation](../../../../MeasureTheory/optimal-transport/wasserstein-gradient-flows-and-the-jko-scheme/jko-scheme/tendsto-jko-fokker-planck.md): JKO convergence for Fokker–Planck Wasserstein gradient flows

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 3.1 (Wasserstein gradient-flow structure of USA). <https://doi.org/10.1090/bull/1863>
