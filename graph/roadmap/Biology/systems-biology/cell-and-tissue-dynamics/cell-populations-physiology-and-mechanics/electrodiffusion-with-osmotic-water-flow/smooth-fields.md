# Smooth Fields

In a [geometry](smooth-geometry.md) with membrane $\Gamma_t$ and regions $\Omega_i(t)$ and $\Omega_e(t)$, consider $N$ solutes with entropy density $\omega$, a function of the concentrations $c = (c_1, \dots, c_N)$ in a set $D \subseteq \mathbb{R}^N$. On each side of the membrane there are concentrations $c$, a velocity and a pressure, all functions of time and space. On the membrane there are passive and active solute fluxes, a water flux and an elastic force $\mathbf F$.

These fields are *smooth and admissible* on the interval $[a, b]$ if the following hold, where smooth functions are infinitely differentiable.

- $D$ is open, $\omega$ is smooth on $D$, the thermal energy $k_B T$ and the viscosity are positive, and the diffusion coefficients, one for each solute and side, are nonnegative.
- For every $t \in [a, b]$, each side and every point $x$ of the closure of its region, the concentrations of that side at $(t, x)$ are nonnegative and lie in $D$, and the concentrations, the velocity and the pressure of that side are smooth in time and space at $(t, x)$. So the fields of each side extend smoothly across the membrane.
- For every $t \in [a, b]$ and $x \in \Gamma_t$, the passive and active solute fluxes, the water flux and the elastic force are smooth in time and space at $(t, x)$.
- For every $t \in [a, b]$, $\omega(c)$ and the [bulk dissipation density](bulk-dissipation-density.md) are integrable over each region, and the [passive dissipation density](passive-dissipation-density.md), the [active power density](active-power-density.md) and $\mathbf F \cdot \mathbf w$, with $\mathbf w$ the [membrane velocity](membrane-velocity.md), are integrable over $\Gamma_t$.
- The [total free energy](total-free-energy.md) is continuous on $[a, b]$.

The source only asks for smooth functions; these conditions make that explicit.

## Sources

- Y. Mori, C. Liu, R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic Water Flow and its Energetic Structure" (2011), Section 2.1 and Theorem 2.1. <https://doi.org/10.48550/arXiv.1101.5193>
