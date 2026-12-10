# Continuous fast-fire limit of the flow-kick map

This page compares a tree–grass savanna model with periodic fire to a continuous model. It asks what the flow-kick dynamics become when fires are frequent and mild, with the fire intensities per unit time held fixed.

**Model.** Let $x \ge 0$ be grass and $y \ge 0$ tree biomass, each scaled by its carrying capacity. Between fires they follow the one-sided Lotka–Volterra flow

$$\dot x = x(1 - x - \alpha y), \qquad \dot y = \delta y(1 - y), \qquad \alpha, \delta > 0.$$

Every $\tau > 0$ time units a fire applies the kicks

$$x(n\tau^+) = (1-k_1)\,x(n\tau^-), \qquad y(n\tau^+) = \big(1 - k_2\,\omega(k_1 x(n\tau^-))\big)\,y(n\tau^-),$$

with grass kill fraction $k_1 \in [0,1)$, maximal tree kill fraction $k_2 \in [0,1]$ and switching function $\omega(\xi) = \xi^2/(a^2 + \xi^2)$, so tree mortality rises steeply once the burned grass $k_1 x$ exceeds the threshold $a > 0$. Let $\Phi$ be the flow-kick map (flow for time $\tau$, then kick), whose fixed points are the post-fire states of periodic solutions.

**Lemma.** With fixed intensities per unit time $r_1 = k_1/\tau$, $r_2 = k_2/\tau$, the flow-kick dynamics converge as $\tau \to 0$ to the flow $\dot x = x(1 - r_1 - x - \alpha y)$, $\dot y = \delta y(1-y)$: frequent mild fires act on grass as extra mortality and, because $\omega(0) = 0$, do not affect trees.

## Expansion

The limit follows from Taylor-expanding the flow-kick map in $\tau$ and taking the limit of the difference quotient $(\Phi(x,y) - (x,y))/\tau$.

## Sources

- A. Hoyer-Leitzel, S. Iams, "Impulsive fire disturbance in a savanna model: tree–grass coexistence states, multiple stable system states, and resilience", Bulletin of Mathematical Biology (2021), Sect. 3.4, Lemma 1, Eq. (17), <https://doi.org/10.1007/s11538-021-00944-x>, PMCID PMC8484106.
