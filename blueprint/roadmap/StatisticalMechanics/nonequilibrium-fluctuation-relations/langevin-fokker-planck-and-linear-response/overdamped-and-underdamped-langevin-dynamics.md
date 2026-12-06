# Overdamped and underdamped Langevin stochastic dynamics

Overdamped and underdamped (Kramers) Langevin equations model Brownian particles coupled to a thermal bath at inverse temperature $\beta > 0$ by balancing friction $\gamma > 0$ against Gaussian white noise via the Einstein noise strength $D = (\beta \gamma)^{-1}$.

Let $d \ge 1$, fix inverse temperature $\beta > 0$, friction coefficient $\gamma > 0$, mass $m > 0$, and a smooth confining potential $U \in C^2(\mathbb{R}^d)$ with $\int_{\mathbb{R}^d} e^{-\beta U(q)}\, dq < \infty$. Let $(W_t)_{t \ge 0}$ be a standard $d$-dimensional Brownian motion.

1. **Overdamped (Smoluchowski) Langevin dynamics.** The position process $(X_t)_{t \ge 0}$ in $\mathbb{R}^d$ solves the Itô stochastic differential equation

$$
dX_t = -\frac{1}{\gamma} \nabla U(X_t)\, dt + \sqrt{\frac{2}{\beta \gamma}}\, dW_t,
$$

with diffusivity $D = (\beta \gamma)^{-1}$ (the Einstein relation in units $k_B = 1$) and infinitesimal backward Kolmogorov generator $\mathcal{L} f = -\gamma^{-1} \nabla U \cdot \nabla f + D \Delta f$. When $U(x) = \frac{\kappa}{2} |x|^2$ is quadratic, $(X_t)$ reduces to the Ornstein–Uhlenbeck process.

2. **Underdamped (Kramers–Langevin) dynamics.** The phase-space process $(q_t, p_t)_{t \ge 0}$ in $\mathbb{R}^d \times \mathbb{R}^d$ with Hamiltonian $H(q, p) = \frac{|p|^2}{2m} + U(q)$ solves

$$
dq_t = \frac{p_t}{m}\, dt,
\qquad
dp_t = \Big(-\nabla U(q_t) - \frac{\gamma}{m}\, p_t\Big)\, dt + \sqrt{\frac{2\gamma}{\beta}}\, dW_t.
$$

Its law $\rho(t, q, p)$ evolves by the Kramers–Fokker–Planck equation $\partial_t \rho = \mathcal{L}_{\mathrm{K}}^* \rho$, for which the canonical phase-space Gibbs density $\rho_{\mathrm{eq}}(q, p) = Z^{-1} e^{-\beta H(q, p)}$ is stationary.

## Depends on

- [Multidimensional Brownian motion](../../../Probability/stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md): the driving $d$-dimensional Brownian motion
- [Pathwise solution of the Langevin equation](../../../Probability/stochastic-calculus/ornstein-uhlenbeck-process/ou-path-solution.md): pathwise Ornstein–Uhlenbeck Langevin equation for quadratic potential
- [Einstein relation](../../../Physics/thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/einstein-relation.md): Einstein fluctuation–dissipation relation $D = (\beta\gamma)^{-1}$

## Proof depends on

- [Pathwise solution of the Langevin equation](../../../Probability/stochastic-calculus/ornstein-uhlenbeck-process/ou-path-solution.md): stochastic integral formulation of linear Langevin dynamics
- [Einstein relation](../../../Physics/thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/einstein-relation.md): matching of noise amplitude to thermal equilibrium variance

## Expansion

This page needs a page that states strong existence and uniqueness, with no explosion, for $d$-dimensional Itô SDEs whose drift is locally Lipschitz and of the confining kind the potential $U$ gives, driven by a $d$-dimensional Brownian motion. The graph's SDE pages are one-dimensional, and its locally Lipschitz page stops at explosion.

## Sources

- G. A. Pavliotis, *Stochastic Processes and Applications: Diffusion Processes, the Fokker–Planck and Langevin Equations*, Texts in Applied Mathematics 60, Springer, 2014, Chapters 4 and 6, [doi:10.1007/978-1-4939-1323-7](https://doi.org/10.1007/978-1-4939-1323-7).
- H. Risken, *The Fokker–Planck Equation*, 2nd ed., Springer, 1996, Chapter 3, [doi:10.1007/978-3-642-61544-3](https://doi.org/10.1007/978-3-642-61544-3).
