# Grassland–savanna transcritical condition

This page concerns a tree–grass savanna model with periodic fire, near the fixed point that has grass but no trees. It asks what condition the fire parameters must meet for a tree–grass coexistence (savanna) state to enter the first quadrant through this grassland state.

**Model.** Let $x \ge 0$ be grass and $y \ge 0$ tree biomass, each scaled by its carrying capacity. Between fires they follow the one-sided Lotka–Volterra flow

$$\dot x = x(1 - x - \alpha y), \qquad \dot y = \delta y(1 - y), \qquad \alpha, \delta > 0.$$

Every $\tau > 0$ time units a fire applies the kicks

$$x(n\tau^+) = (1-k_1)\,x(n\tau^-), \qquad y(n\tau^+) = \big(1 - k_2\,\omega(k_1 x(n\tau^-))\big)\,y(n\tau^-),$$

with grass kill fraction $k_1 \in [0,1)$, maximal tree kill fraction $k_2 \in [0,1]$ and switching function $\omega(\xi) = \xi^2/(a^2 + \xi^2)$, so tree mortality rises steeply once the burned grass $k_1 x$ exceeds the threshold $a > 0$. Let $\Phi$ be the flow-kick map (flow for time $\tau$, then kick), whose fixed points are the post-fire states of periodic solutions. The first quadrant is the set $x \ge 0$, $y \ge 0$. A tree–grass coexistence fixed point is a fixed point of $\Phi$ with $x \neq 0$ and $y \neq 0$. The grass-only fixed point of $\Phi$ is $(x_g, 0)$, with

$$x_g = \frac{1 - (1-k_1)e^{\tau}}{1 - e^{\tau}}.$$

**Theorem.** For $k_1 < 1 - e^{-\tau}$, a necessary condition for a tree–grass coexistence fixed point to cross into the first quadrant through $(x_g, 0)$ is

$$1 - e^{\delta\tau}\big(1 - k_2\,\omega(\xi_g)\big) = 0, \qquad \xi_g = \frac{k_1 x_g}{1 - k_1}.$$

## Expansion

A coexistence branch meets $(x_g,0)$ when the tree-direction multiplier of $\Phi$ there equals 1. A small tree population grows by $e^{\delta\tau}$ during the flow and is multiplied by $1 - k_2\omega(\xi_g)$ at the fire, where $\xi_g$ is the grass burned, i.e. $k_1$ times the pre-fire grass $x_g/(1-k_1)$.

## Sources

- A. Hoyer-Leitzel, S. Iams, "Impulsive fire disturbance in a savanna model: tree–grass coexistence states, multiple stable system states, and resilience", Bulletin of Mathematical Biology (2021), Theorem 1, Eq. (8), <https://doi.org/10.1007/s11538-021-00944-x>, PMCID PMC8484106.
