# Grass-only fixed point of the fire flow-kick map

This page concerns a tree–grass savanna model in which a fire kicks grass and tree biomass every $\tau$ time units. It asks whether the flow-kick map has a fixed point with grass but no trees. It also asks where that point lies, and how it appears as the grass kill fraction changes.

**Model.** Let $x \ge 0$ be grass and $y \ge 0$ tree biomass, each scaled by its carrying capacity. Between fires they follow the one-sided Lotka–Volterra flow

$$\dot x = x(1 - x - \alpha y), \qquad \dot y = \delta y(1 - y), \qquad \alpha, \delta > 0.$$

Every $\tau > 0$ time units a fire applies the kicks

$$x(n\tau^+) = (1-k_1)\,x(n\tau^-), \qquad y(n\tau^+) = \big(1 - k_2\,\omega(k_1 x(n\tau^-))\big)\,y(n\tau^-),$$

with grass kill fraction $k_1 \in [0,1)$, maximal tree kill fraction $k_2 \in [0,1]$ and switching function $\omega(\xi) = \xi^2/(a^2 + \xi^2)$, where $a > 0$ is a threshold. Let $\Phi$ be the flow-kick map (flow for time $\tau$, then kick), whose fixed points are the post-fire states of periodic solutions. The first quadrant is the set $x \ge 0$, $y \ge 0$. The origin $(0,0)$, with both vegetation types extinct, is a fixed point of $\Phi$ for all $k_1, k_2, \tau$.

**Theorem.** $\Phi$ has a grass-only fixed point $(x_g, 0)$ with

$$x_g = \frac{1 - (1-k_1)e^{\tau}}{1 - e^{\tau}},$$

which lies in the first quadrant exactly when $k_1 \le 1 - e^{-\tau}$; it enters through a transcritical bifurcation with the origin at $k_1 = 1 - e^{-\tau}$.

## Expansion

On $y = 0$ the grass follows the logistic flow, so the map is $x \mapsto (1-k_1)xe^{\tau}/(1 + x(e^\tau - 1))$, whose nonzero fixed point is $x_g$.

## Sources

- A. Hoyer-Leitzel, S. Iams, "Impulsive fire disturbance in a savanna model: tree–grass coexistence states, multiple stable system states, and resilience", Bulletin of Mathematical Biology (2021), Sect. 3.2, Eqs. (6)–(7) (credited there to Theorem 3.1 of Tamen et al. 2016), <https://doi.org/10.1007/s11538-021-00944-x>, PMCID PMC8484106.
