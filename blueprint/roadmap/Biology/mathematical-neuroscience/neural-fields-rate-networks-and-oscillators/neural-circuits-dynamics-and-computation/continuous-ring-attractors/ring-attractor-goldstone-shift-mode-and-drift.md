# Goldstone shift mode, perturbation drift, and Brownian diffusion on a ring attractor

Rotational equivariance of a continuous ring attractor forces the angular derivative of any bump equilibrium to be a zero eigenmode of the linearization, governing weak-input bump drift and noise-driven phase diffusion along the ring.

**Theorem.** Let $\bar{m} : \mathbb{S}^1 \to [0, \infty)$ be a smooth (or piecewise-$C^1$ non-constant) stationary bump solution of the $O(2)$-invariant ring neural field

$$
\tau\,\partial_t m(\theta, t) = -m(\theta, t) + f\!\left(\int_{-\pi}^{\pi} J(\theta - \theta') m(\theta', t)\,\frac{d\theta'}{2\pi} + I_0\right)
$$

with smooth gain $f$ and even kernel $J$, and denote by $\mathcal{L}$ the linearization of the right-hand side at $\bar{m}$:

$$
(\mathcal{L} v)(\theta) = -v(\theta) + f'(\bar{h}(\theta)) \int_{-\pi}^{\pi} J(\theta - \theta') v(\theta')\,\frac{d\theta'}{2\pi}.
$$

where $\bar{h}(\theta) = \int_{-\pi}^{\pi} J(\theta - \theta')\bar{m}(\theta')\,\frac{d\theta'}{2\pi} + I_0$, so that $\bar{m} = f(\bar{h})$.

1. *Neutral Goldstone shift mode:* Differentiating the equilibrium equation with respect to $\theta$ gives $\mathcal{L}(\bar{m}') = 0$, so $\psi_0 = \bar{m}' \not\equiv 0$ is a zero eigenfunction of $\mathcal{L}$.
2. *Weak-input drift:* Equip $L^2(\mathbb{S}^1)$ with the normalized inner product $\langle u, v \rangle = (2\pi)^{-1}\int_{-\pi}^{\pi} u v\, d\theta$. Assume $0$ is a simple isolated eigenvalue of $\mathcal{L}$ with nonzero adjoint eigenfunction $\psi_0^\dagger$ ($\mathcal{L}^* \psi_0^\dagger = 0$) satisfying $\langle \psi_0^\dagger, \bar{m}' \rangle \ne 0$. Under a small input perturbation $\varepsilon\, \delta I(\theta)$, the bump phase $\theta_0(t)$ evolves to first order in $\varepsilon$ as

    $$
    \tau\,\dot{\theta}_0(t) = -\varepsilon\, \frac{\langle \psi_0^\dagger,\; f'(\bar{h})\,\delta I(\cdot + \theta_0(t))\rangle}{\langle \psi_0^\dagger,\; \bar{m}' \rangle} + O(\varepsilon^2).
    $$

3. *Small-noise phase diffusion:* Under weak additive cylindrical white noise $\sigma\, dW(\theta, t)$ with unit covariance on $L^2(\mathbb{S}^1)$ ($0 < \sigma \ll 1$), projecting onto $\psi_0^\dagger$ yields leading-order Brownian diffusion of $\theta_0(t)$ with effective diffusion coefficient

    $$
    D_{\mathrm{bump}} = \frac{\sigma^2 \|\psi_0^\dagger\|_2^2}{2\tau^2 \langle \psi_0^\dagger, \bar{m}' \rangle^2} + O(\sigma^4).
    $$

**Derivation.** Rotational invariance implies $\bar{m}(\theta - \theta_0)$ is an equilibrium for every $\theta_0$; differentiating at $\theta_0 = 0$ yields $\mathcal{L}\bar{m}' = 0$. Expanding $m(\theta, t) = \bar{m}(\phi) + \varepsilon v(\phi, t)$ with $\phi = \theta - \theta_0(t)$ and applying the Fredholm solvability condition $\langle \psi_0^\dagger, \cdot \rangle = 0$ eliminates $v$ and gives both the drift velocity and the noise variance.

## Depends on

- [Turing bifurcation and marginal bump equilibria of the ring attractor](ring-attractor-turing-bifurcation-and-marginal-phase.md)

## Proof depends on

- [Turing bifurcation and marginal bump equilibria of the ring attractor](ring-attractor-turing-bifurcation-and-marginal-phase.md)

## Sources

- R. Ben-Yishai, R. L. Bar-Or, and H. Sompolinsky, "Theory of orientation tuning in visual cortex," *Proceedings of the National Academy of Sciences* 92(9) (1995), 3844–3848. <https://doi.org/10.1073/pnas.92.9.3844>
- Z. P. Kilpatrick and B. Ermentrout, "Wandering bumps in stochastic neural fields," *SIAM Journal on Applied Dynamical Systems* 12(1) (2013), 61–94. <https://doi.org/10.1137/120877106>
- Y. Burak and I. R. Fiete, "Fundamental limits on persistent activity in networks of noisy neurons," *Proceedings of the National Academy of Sciences* 109(43) (2012), 17645–17650. <https://doi.org/10.1073/pnas.1117386109>
