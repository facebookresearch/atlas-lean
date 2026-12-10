# Mean-field continuity equation for self-attention

Viewing a sequence of unit tokens through its empirical distribution lifts continuous-time self-attention to a nonlocal continuity equation on the space of Borel probability measures $\mathcal{P}(\mathbb{S}^{d-1})$.

Let $d \ge 2$ and $\beta \ge 0$. For a Borel probability measure $\mu \in \mathcal{P}(\mathbb{S}^{d-1})$, define the partition function

$$
Z_\beta[\mu](x) = \int_{\mathbb{S}^{d-1}} e^{\beta \langle x, y \rangle}\, d\mu(y) \ge e^{-\beta} > 0, \qquad x \in \mathbb{S}^{d-1},
$$

and the tangent vector fields on $\mathbb{S}^{d-1}$ for identity-value normalized and unnormalized self-attention:

$$
\mathcal{X}_{\mathrm{SA}}[\mu](x) = \mathbf{P}_{x^\perp}\!\left(\frac{1}{Z_\beta[\mu](x)} \int_{\mathbb{S}^{d-1}} e^{\beta \langle x, y \rangle}\, y\, d\mu(y)\right), \qquad \mathcal{X}_{\mathrm{USA}}[\mu](x) = \mathbf{P}_{x^\perp}\!\left(\int_{\mathbb{S}^{d-1}} e^{\beta \langle x, y \rangle}\, y\, d\mu(y)\right).
$$

A narrowly continuous curve $t \mapsto \mu_t \in \mathcal{P}(\mathbb{S}^{d-1})$ on $[0, T]$ solves the **self-attention continuity equation** (for $\mathcal{X} \in \{\mathcal{X}_{\mathrm{SA}}, \mathcal{X}_{\mathrm{USA}}\}$) in the weak sense if for every test function $\varphi \in C^\infty(\mathbb{S}^{d-1})$ and $t \in [0, T]$,

$$
\frac{d}{dt} \int_{\mathbb{S}^{d-1}} \varphi(x)\, d\mu_t(x) = \int_{\mathbb{S}^{d-1}} \langle \nabla_{\mathbb{S}^{d-1}} \varphi(x),\, \mathcal{X}[\mu_t](x) \rangle\, d\mu_t(x),
$$

written formally as $\partial_t \mu_t + \operatorname{div}_{\mathbb{S}^{d-1}}(\mu_t \mathcal{X}[\mu_t]) = 0$. When $\mu_0 = \frac{1}{n} \sum_{i=1}^n \delta_{x_i(0)}$, the empirical measure $\mu_t = \frac{1}{n}\sum_{i=1}^n \delta_{x_i(t)}$ of the particle ODE is an exact weak solution.

## Depends on

- [Continuous-time spherical self-attention ODE](continuous-time-self-attention-ode.md)

## Proof depends on

- [Continuous-time spherical self-attention ODE](continuous-time-self-attention-ode.md)

## Background

- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md): Wasserstein metric on probability measures

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 2.3 and Section 3.1. <https://doi.org/10.1090/bull/1863>
