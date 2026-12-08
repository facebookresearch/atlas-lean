# Probability-flow ODE matches forward diffusion marginals

The deterministic ODE $\dot{x}_t = f(x_t, t) - \frac{1}{2} g(t)^2 \nabla \log p_t(x_t)$ satisfies the same Fokker–Planck continuity equation as the forward SDE, producing identical time-$t$ marginal densities $p_t$.

Let $d \ge 1$ and $T > 0$, and let $(p_t)_{t \in [0, T]}$ be the smooth, strictly positive marginal densities of the forward Itô SDE $dX_t = f(X_t, t)\, dt + g(t)\, dW_t$ ($X_0 \sim p_0$), solving the Fokker–Planck equation

$$
\partial_t p_t(x) = -\nabla \cdot \bigl(p_t(x) f(x, t)\bigr) + \frac{1}{2} g(t)^2 \Delta p_t(x).
$$

Define the **probability-flow ODE** vector field

$$
\tilde{f}(x, t) = f(x, t) - \frac{1}{2} g(t)^2 \nabla \log p_t(x),
$$

and assume $\tilde{f}$ is regular enough to generate a unique flow $\psi_t$ on the whole interval $[0, T]$.

Because $\Delta p_t = \nabla \cdot (p_t \nabla \log p_t)$, the Fokker–Planck equation rewrites identically as the deterministic continuity equation

$$
\partial_t p_t(x) + \nabla \cdot \bigl(p_t(x) \tilde{f}(x, t)\bigr) = 0.
$$

Consequently, the deterministic ODE $\dot{x}_t = \tilde{f}(x_t, t)$ initialized at $x_0 \sim p_0$ (or solved backward from $x_T \sim p_T$) has the exact same marginal density $p_t$ as the stochastic diffusion $X_t$ at every time $t \in [0, T]$. Note the factor $\frac{1}{2} g(t)^2$, half the score drift coefficient $g(t)^2$ of the reverse-time SDE.

## Depends on

- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)
- [Probability paths, flow maps, and the continuity equation](probability-path-and-continuity-equation.md)

## Proof depends on

- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)
- [Probability paths, flow maps, and the continuity equation](probability-path-and-continuity-equation.md)

## Background

- [Exact probability-flow solution for Gaussian data](../score-matching-and-tweedie/gaussian-probability-flow-exact-solution.md): exact Gaussian probability-flow ODE solution
- [Probability flow ODE and non-identifiability of force fields](../../../../Biology/systems-biology/stochastic-biochemical-dynamics/probability-flow-inference-from-cross-sectional-snapshots/probability-flow-ode-and-nonidentifiability-of-force-fields.md): time-homogeneous probability-flow ODE and nonidentifiability of force fields

## Sources

- Y. Song, J. Sohl-Dickstein, D. P. Kingma, A. Kumar, S. Ermon, and B. Poole, *Score-based generative modeling through stochastic differential equations*, Ninth International Conference on Learning Representations (ICLR 2021), Section 4.3 and Appendix D.1. <https://openreview.net/forum?id=PxTIG12RRHS>
