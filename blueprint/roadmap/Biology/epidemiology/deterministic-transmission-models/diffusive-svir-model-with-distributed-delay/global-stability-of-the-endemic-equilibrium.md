# Global stability of the endemic equilibrium

This page concerns the long-time behaviour of the diffusive SVIR model with distributed delay, imperfect vaccine and general incidence when the infection can persist. It asks for a condition on the basic reproduction number under which every solution tends to the endemic equilibrium.

On a bounded smooth domain $\Omega \subset \mathbb R^n$ with homogeneous Neumann boundary conditions, let $S,V,I$ be the densities of susceptible, vaccinated (imperfectly protected) and infected individuals at time $t$ and position $x$, governed by

$$\partial_t S - d_S\Delta S = \Lambda - S\int_0^k g(\tau) f(I(t-\tau,x))\,d\tau - (\mu+\alpha)S,$$

$$\partial_t V - d_V\Delta V = \alpha S - V\int_0^k g(\tau) h(I(t-\tau,x))\,d\tau - (\gamma_1+\mu)V,$$

$$\partial_t I - d_I\Delta I = S\int_0^k g(\tau) f(I(t-\tau,x))\,d\tau + V\int_0^k g(\tau) h(I(t-\tau,x))\,d\tau - (\gamma+\mu+c)I.$$

The recovered class does not enter these equations and is dropped. Here $\Delta$ is the Laplacian in $x$, $d_S,d_V,d_I$ are the diffusion rates, all positive, $\Lambda$ is recruitment, $\mu$ natural death, $\alpha$ vaccination rate, $1/\gamma_1$ the time to immunity after vaccination, $\gamma$ recovery, $c$ disease death, $k$ the maximum time taken to become infectious, and the delay kernel $g \ge 0$ on $[0,k]$ satisfies $\int_0^k g = 1$. The incidence functions $f,h$ are $C^1$ with $f(0) = h(0) = 0$ and satisfy

- $(H_1)$ $f(I) > 0$, $h(I) > 0$ for $I > 0$;
- $(H_2)$ $f' > 0$, $h' > 0$, $f'' \le 0$, $h'' \le 0$ on $[0,\infty)$.

With $S_0 = \Lambda/(\mu+\alpha)$ and $V_0 = \alpha\Lambda/\big((\mu+\alpha)(\gamma_1+\mu)\big)$, the basic reproduction number is

$$\mathcal R_0 = \frac{S_0 f'(0) + V_0 h'(0)}{\gamma+\mu+c}.$$

The endemic equilibrium $E^* = (S^*,V^*,I^*)$ is a solution constant in $t$ and $x$ with $I^* > 0$. At it the delay integrals reduce to $S^*f(I^*)$ and $V^*h(I^*)$, because $\int_0^k g = 1$, so $S^* = \Lambda/(f(I^*)+\mu+\alpha)$ and $V^* = \alpha\Lambda/\big((h(I^*)+\gamma_1+\mu)(f(I^*)+\mu+\alpha)\big)$.

**Theorem.** If $\mathcal R_0 > 1$, $E^*$ is globally asymptotically stable.

## Expansion

Global stability uses Volterra-type Lyapunov functionals $\int_\Omega \big(S^*\phi(S/S^*) + V^*\phi(V/V^*) + I^*\phi(I/I^*)\big)dx$ with $\phi(u) = u - 1 - \ln u$, plus delay integrals of $\phi$ applied to the incidence ratios; Neumann boundary conditions make the diffusion contributions nonpositive after integration by parts, and LaSalle's invariance principle concludes.

## Sources

- Achraf Zinihi, Mostafa Tahiri, Moulay Rchid Sidi Ammi, "Stability analysis of a diffusive SVIR epidemic model with distributed delay, imperfect vaccine and general incidence rate", arXiv (2024). Theorem 4 (Section 5). <https://doi.org/10.48550/arXiv.2405.15478>. Published version: in Mathematical Analysis (Chapman and Hall/CRC, 2025), 344–366, <https://doi.org/10.1201/9781003530602-15>; the locator above refers to the arXiv version.
