# Well-posedness of the diffusive SVIR model

This page concerns a reaction–diffusion SVIR epidemic model with a distributed latency delay, an imperfect vaccine and general incidence functions. It asks whether each nonnegative initial history gives a solution, whether that solution is unique and nonnegative, and whether it exists for all time.

On a bounded smooth domain $\Omega \subset \mathbb R^n$ with homogeneous Neumann boundary conditions ($\partial S/\partial\nu = \partial V/\partial\nu = \partial I/\partial\nu = \partial R/\partial\nu = 0$ on $\partial\Omega$, where $\nu$ is the outward normal), let $S,V,I,R$ be the densities of susceptible, vaccinated (imperfectly protected), infected and recovered individuals at time $t$ and position $x$, governed by

$$\partial_t S - d_S\Delta S = \Lambda - S\int_0^k g(\tau) f(I(t-\tau,x))\,d\tau - (\mu+\alpha)S,$$

$$\partial_t V - d_V\Delta V = \alpha S - V\int_0^k g(\tau) h(I(t-\tau,x))\,d\tau - (\gamma_1+\mu)V,$$

$$\partial_t I - d_I\Delta I = S\int_0^k g(\tau) f(I(t-\tau,x))\,d\tau + V\int_0^k g(\tau) h(I(t-\tau,x))\,d\tau - (\gamma+\mu+c)I,$$

$$\partial_t R - d_R\Delta R = \gamma_1 V + \gamma I - \mu R.$$

Here $\Delta$ is the Laplacian in $x$, $d_S,d_V,d_I,d_R$ are the diffusion rates, all positive, $\Lambda$ is recruitment, $\mu$ natural death, $\alpha$ vaccination rate, $1/\gamma_1$ the time to immunity after vaccination, $\gamma$ recovery, $c$ disease death, $k$ the maximum time taken to become infectious, and the delay kernel $g \ge 0$ on $[0,k]$ satisfies $\int_0^k g = 1$. The incidence functions $f,h$ are $C^1$ with $f(0) = h(0) = 0$ and satisfy

- $(H_1)$ $f(I) > 0$, $h(I) > 0$ for $I > 0$;
- $(H_2)$ $f' > 0$, $h' > 0$, $f'' \le 0$, $h'' \le 0$ on $[0,\infty)$.

An initial history is a map $\Phi$ on $[-k,0]$ whose value $\Phi(\theta) = \big(S(\theta,\cdot),V(\theta,\cdot),I(\theta,\cdot),R(\theta,\cdot)\big)$ at each $\theta \in [-k,0]$ is a continuous function from $\bar\Omega$ to $\mathbb R^4$. It is continuous when $\Phi$ is continuous in $\theta$ for the sup norm, and nonnegative when all four components are nonnegative.

**Theorem.** For any nonnegative continuous initial history the system has a unique nonnegative global solution $(S,V,I,R)$, defined for all $t \ge 0$ and $x \in \Omega$.

## Sources

- Achraf Zinihi, Mostafa Tahiri, Moulay Rchid Sidi Ammi, "Stability analysis of a diffusive SVIR epidemic model with distributed delay, imperfect vaccine and general incidence rate", arXiv (2024). Section 2 (model and hypotheses), Theorem 1 (Section 3). <https://doi.org/10.48550/arXiv.2405.15478>. Published version: in Mathematical Analysis (Chapman and Hall/CRC, 2025), 344–366, <https://doi.org/10.1201/9781003530602-15>; the locator above refers to the arXiv version.
