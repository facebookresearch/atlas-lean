# Crawl-by transient at resource carrying capacity

This page concerns a pulsed consumer–resource model with group defense in the regime where the resource-only equilibrium is unstable. It asks how many reproductive pulses a trajectory started next to that equilibrium spends near it before the resource starts to decline.

**Model.** Consumers $p_m \ge 0$ and resource $n_m \ge 0$ (nondimensionalized) at reproductive pulse $m$ obey

$$p_{m+1} = \delta_p p_m + \frac{\gamma_p\,p_m n_m}{1 + \sigma n_m^2}, \qquad n_{m+1} = \delta_n n_m \exp\!\Big(-\frac{\gamma_n p_m}{1 + \sigma n_m^2}\Big) + \frac{R\,n_m\,e^{-p_m}}{1 + n_m},$$

with between-pulse survival $\delta_p, \delta_n \in (0,1)$, consumption parameters $\gamma_p, \gamma_n > 0$, group-defense strength $\sigma > 0$ (a Holling type IV response, decreasing for large resource density) and resource recruitment $R > 0$ with Beverton–Holt density dependence. Let $(0, n^*)$ be the resource-only equilibrium and assume $n^* > 1/\sqrt\sigma$ (the density of maximal consumption), so group defense acts below carrying capacity, and $n^* \ne \sqrt{(1-\delta_p)/(\sigma\delta_p)}$. The equilibria $(0, n^*)$ and a coexistence saddle undergo a transcritical bifurcation at

$$\gamma_p^* = \frac{(1-\delta_p)(1 + \sigma n^{*2})}{n^*};$$

$(0,n^*)$ is stable for $\gamma_p < \gamma_p^*$ and unstable for $\gamma_p > \gamma_p^*$. Here $(p_0, n_0)$ is the initial state at pulse $m = 0$, and $M$ counts reproductive pulses.

**Theorem.** If $\gamma_p > \gamma_p^*$, set $\lambda_1 = \delta_p + \gamma_p n^*/(1 + \sigma n^{*2}) > 1$, and let $0 < \varepsilon \ll 1$. From $(p_0, n_0) = (\varepsilon, n^* - \varepsilon)$, the system stays near $(0, n^*)$ and the resource begins to decline after approximately

$$M = O\!\left(\frac{\log(1/\varepsilon)}{\log\lambda_1}\right)$$

pulses.

## Remarks

The source's claims beyond the statement above. For $\gamma_p$ slightly below $\gamma_p^*$, trajectories converge to $(0,n^*)$ only after long pseudo-oscillations (a ghost of the cycle present for $\gamma_p > \gamma_p^*$), whose duration is fitted numerically by a power law $\tau \approx A(\gamma_p^* - \gamma_p)^{-B}$ (the source's section "Ghost Attractors").

## Sources

- J. Arroyo-Esquivel, A. Hastings, M. L. Baskett, "Characterizing long transients in consumer-resource systems with group defense and discrete reproductive pulses", Bulletin of Mathematical Biology (2022), Model section (Eqs. (4)–(5)), Theorem 3, Eqs. (8)–(9), section "Ghost Attractors", <https://doi.org/10.1007/s11538-022-01059-7>, PMCID PMC9376152.
