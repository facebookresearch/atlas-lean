# Overdamped Smoluchowski equation in a periodic potential

The one-dimensional overdamped Fokker–Planck (Smoluchowski) equation governs the probability density $P(x, t)$ of a Brownian particle moving with friction $\gamma > 0$ and diffusivity $D = k_B T / \gamma$ in an $L$-periodic potential $U$ under a constant external force $F$.

**Definition.** Fix spatial period $L > 0$, viscous friction coefficient $\gamma > 0$, temperature $T > 0$ ($k_B > 0$), diffusion coefficient $D = k_B T / \gamma > 0$, external force $F \in \mathbb{R}$, and a smooth $L$-periodic potential $U \in C^2(\mathbb{R})$ with $U(x + L) = U(x)$ for all $x \in \mathbb{R}$. Define the **tilted potential** $\tilde{U}(x) = U(x) - F x$.

The **overdamped Smoluchowski equation** for the probability current $J(x, t) = -\frac{1}{\gamma}\bigl(U'(x) - F\bigr) P(x, t) - D\,\partial_x P(x, t)$ has as its classical reduced solutions the functions $P : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ such that, for $t \ge 0$, $P(\cdot, t)$ is nonnegative, $L$-periodic and interval integrable on $[0, L]$ with $\int_0^L P(x, t)\,dx = 1$; and, for $t > 0$, the slice $P(\cdot, t)$ is $C^2$ and $\partial_t P(x, t)$ exists and equals $-\partial_x J(x, t)$ for every $x$.

## Sources

- H. Risken, *The Fokker-Planck Equation: Methods of Solution and Applications*, 2nd ed., Springer (1989; 2nd printing 1996), Ch. 11, §§11.1–11.2. <https://doi.org/10.1007/978-3-642-61544-3>
- P. Reimann, "Brownian motors: noisy transport far from equilibrium", *Physics Reports* 361(2–4) (2002), 57–265, Sec. 2, Eqs. (2.14), (2.21)–(2.30) and (2.34)–(2.35). <https://doi.org/10.1016/S0370-1573(01)00081-3>
