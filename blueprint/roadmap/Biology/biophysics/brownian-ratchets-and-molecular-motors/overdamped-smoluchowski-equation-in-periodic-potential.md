# Overdamped Smoluchowski equation in a periodic potential

The one-dimensional overdamped Fokker–Planck (Smoluchowski) equation governs the probability density $P(x, t)$ of a Brownian particle moving with friction $\gamma > 0$ and diffusivity $D = k_B T / \gamma$ in an $L$-periodic potential $U$ under a constant external force $F$.

**Definition.** Fix spatial period $L > 0$, viscous friction coefficient $\gamma > 0$, temperature $T > 0$ ($k_B > 0$), diffusion coefficient $D = k_B T / \gamma > 0$, external force $F \in \mathbb{R}$, and a smooth $L$-periodic potential $U \in C^2(\mathbb{R})$ with $U(x + L) = U(x)$ for all $x \in \mathbb{R}$. Define the **tilted potential** $\tilde{U}(x) = U(x) - F x$.

The **overdamped Smoluchowski (Fokker–Planck) equation** for the reduced $L$-periodic probability density $P(x, t) \ge 0$ ($P(x + L, t) = P(x, t)$, $\int_0^L P(x, t)\,dx = 1$) is the continuity equation

$$\partial_t P(x, t) = -\partial_x J(x, t),$$

with **probability current**

$$J(x, t) = -\frac{1}{\gamma} \bigl(U'(x) - F\bigr) P(x, t) - D\,\partial_x P(x, t) = -D\, e^{-\beta \tilde{U}(x)} \partial_x \!\left(e^{\beta \tilde{U}(x)} P(x, t)\right),$$

where $\beta = (k_B T)^{-1} = (\gamma D)^{-1}$. A **stationary solution** satisfies $\partial_x J = 0$, so $J(x) \equiv J$ is spatially constant, and the **mean drift velocity** is $v = L J$.

## Depends on

- [Smoluchowski's steady radial current](../diffusion-limited-rate/current-eq-smoluchowski.md)

## Proof depends on

None.

## Sources

- H. Risken, *The Fokker-Planck Equation: Methods of Solution and Applications*, 2nd ed., Springer (1989; 2nd printing 1996), Ch. 11, §§11.1–11.2. <https://doi.org/10.1007/978-3-642-61544-3>
- P. Reimann, "Brownian motors: noisy transport far from equilibrium", *Physics Reports* 361(2–4) (2002), 57–265, Sec. 2, Eqs. (2.14), (2.21)–(2.30) and (2.34)–(2.35). <https://doi.org/10.1016/S0370-1573(01)00081-3>
