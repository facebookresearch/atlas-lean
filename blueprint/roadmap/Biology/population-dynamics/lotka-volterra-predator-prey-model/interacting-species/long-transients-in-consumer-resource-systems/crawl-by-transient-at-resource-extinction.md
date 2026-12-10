# Crawl-by transient at resource extinction

This page concerns a pulsed consumer–resource model with group defense that starts with very many consumers and a moderate resource density. It asks how many reproductive pulses pass before the resource, which the consumers drive close to extinction, starts to recover.

**Model.** Consumers $p_m \ge 0$ and resource $n_m \ge 0$ (nondimensionalized) at reproductive pulse $m$ obey

$$p_{m+1} = \delta_p p_m + \frac{\gamma_p\,p_m n_m}{1 + \sigma n_m^2}, \qquad n_{m+1} = \delta_n n_m \exp\!\Big(-\frac{\gamma_n p_m}{1 + \sigma n_m^2}\Big) + \frac{R\,n_m\,e^{-p_m}}{1 + n_m},$$

with between-pulse survival $\delta_p, \delta_n \in (0,1)$, consumption parameters $\gamma_p, \gamma_n > 0$, group-defense strength $\sigma > 0$ (a Holling type IV response, decreasing for large resource density) and resource recruitment $R > 0$ with Beverton–Holt density dependence. Assume $R > 1 - \delta_n$ (equivalently $\delta_n + R > 1$), so that the resource replenishes itself in the absence of consumers and the extinction equilibrium $(0,0)$ is a saddle that repels in the $n$-direction. Here $(p_0, n_0)$ is the initial state at pulse $m = 0$, $\varepsilon$ is a small positive parameter, and $M$ counts reproductive pulses.

**Theorem.** Let $\varepsilon \ll 1$. If $p_0$ is of order $\varepsilon^{-1}$ and $n_0$ of order 1, the resource collapses to near zero and recovers only after approximately

$$M = O\!\left(\frac{\log\varepsilon}{\log\delta_p}\right)$$

pulses, the time for consumers to decay by their survival factor $\delta_p$ from order $\varepsilon^{-1}$ to order 1.

## Expansion

At resource extinction the consumer equation reduces to $p_{m+1} \approx \delta_p p_m$, so a consumer density of order $\varepsilon^{-1}$ needs $\log\varepsilon/\log\delta_p$ pulses to fall to order 1 and release the resource.

## Sources

- J. Arroyo-Esquivel, A. Hastings, M. L. Baskett, "Characterizing long transients in consumer-resource systems with group defense and discrete reproductive pulses", Bulletin of Mathematical Biology (2022), Theorem 1, Eq. (7), <https://doi.org/10.1007/s11538-022-01059-7>, PMCID PMC9376152.
