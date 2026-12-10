# Pulsed consumer–resource model: global attractor

This page concerns the long-term behaviour of a nondimensionalized consumer–resource model in which the resource defends itself in groups and both populations reproduce in discrete pulses. It asks where, in the closed first quadrant, all trajectories of the pulse map end up.

**Model.** Consumers $p_m \ge 0$ and resource $n_m \ge 0$ (nondimensionalized) at reproductive pulse $m$ obey

$$p_{m+1} = \delta_p p_m + \frac{\gamma_p\,p_m n_m}{1 + \sigma n_m^2}, \qquad n_{m+1} = \delta_n n_m \exp\!\Big(-\frac{\gamma_n p_m}{1 + \sigma n_m^2}\Big) + \frac{R\,n_m\,e^{-p_m}}{1 + n_m},$$

with between-pulse survival $\delta_p, \delta_n \in (0,1)$, consumption parameters $\gamma_p, \gamma_n > 0$, group-defense strength $\sigma > 0$ (a Holling type IV response, decreasing for large resource density) and resource recruitment $R > 0$ with Beverton–Holt density dependence. The closed first quadrant is $\{(p, n) \in \mathbb{R}^2 : p \ge 0,\ n \ge 0\}$. Let $(0, n^*)$ be the resource-only equilibrium, in which consumers are absent and the resource sits at its carrying capacity $n^*$.

**Theorem.** The system has a compact, connected global attractor in the closed first quadrant.

## Expansion

Existence of the global attractor follows from showing the pulse map is point dissipative and compact on the first quadrant (Theorem 2.9 of Magal and Zhao), using that the resource multiplier is below 1 above $n^*$, and connectedness from a result of Gobbino and Sardella.

## Sources

- J. Arroyo-Esquivel, A. Hastings, M. L. Baskett, "Characterizing long transients in consumer-resource systems with group defense and discrete reproductive pulses", Bulletin of Mathematical Biology (2022), Theorem 2, <https://doi.org/10.1007/s11538-022-01059-7>, PMCID PMC9376152.
