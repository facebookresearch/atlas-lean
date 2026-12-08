# Forest–savanna transcritical condition

This page concerns a tree–grass savanna model with periodic fire, near the forest-only state with no grass and trees at carrying capacity. It asks what condition the fire parameters must meet for a tree–grass coexistence (savanna) state to enter the first quadrant through this forest state, which is present under every fire regime.

**Model.** Let $x \ge 0$ be grass and $y \ge 0$ tree biomass, each scaled by its carrying capacity. Between fires they follow the one-sided Lotka–Volterra flow

$$\dot x = x(1 - x - \alpha y), \qquad \dot y = \delta y(1 - y), \qquad \alpha, \delta > 0.$$

Every $\tau > 0$ time units a fire applies the kicks

$$x(n\tau^+) = (1-k_1)\,x(n\tau^-), \qquad y(n\tau^+) = \big(1 - k_2\,\omega(k_1 x(n\tau^-))\big)\,y(n\tau^-),$$

with grass kill fraction $k_1 \in [0,1)$, maximal tree kill fraction $k_2 \in [0,1]$ and switching function $\omega(\xi) = \xi^2/(a^2 + \xi^2)$, so tree mortality rises steeply once the burned grass $k_1 x$ exceeds the threshold $a > 0$. The disturbance parameters are $k_1$, $k_2$ and $\tau$. Let $\Phi$ be the flow-kick map (flow for time $\tau$, then kick), whose fixed points are the post-fire states of periodic solutions. A point $(x,y)$ is a fixed point of $\Phi$ when $\Phi(x,y) = (x,y)$. The first quadrant is the set $x \ge 0$, $y \ge 0$. A coexistence fixed point is a fixed point of $\Phi$ with $x \neq 0$ and $y \neq 0$.

**Theorem.** $(0,1)$ is a fixed point for all disturbance parameters, and a necessary condition for a coexistence fixed point to cross into the first quadrant through $(0,1)$ is

$$1 - (1-k_1)\,e^{(1-\alpha)\tau} = 0,$$

independent of $k_2$.

## Expansion

At $(0,1)$ a small grass population grows at rate $1 - \alpha$ under full tree cover and loses the fraction $k_1$ at each fire, giving multiplier $(1-k_1)e^{(1-\alpha)\tau}$.

## Sources

- A. Hoyer-Leitzel, S. Iams, "Impulsive fire disturbance in a savanna model: tree–grass coexistence states, multiple stable system states, and resilience", Bulletin of Mathematical Biology (2021), Theorem 2 with its proof, Eqs. (13)–(14), and the note after it, <https://doi.org/10.1007/s11538-021-00944-x>, PMCID PMC8484106.
