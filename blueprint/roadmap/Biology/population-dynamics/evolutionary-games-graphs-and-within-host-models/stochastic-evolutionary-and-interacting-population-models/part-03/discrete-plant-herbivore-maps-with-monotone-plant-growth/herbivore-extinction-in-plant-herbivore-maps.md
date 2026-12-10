# Herbivore extinction in plant–herbivore maps

This page concerns two discrete-time plant–herbivore maps with monotone, contest-type plant growth. It asks under which condition on the attack parameter and the plant's largest fixed point the herbivore population dies out, and where solutions go in that case.

**Model.** Let $P_t\ge 0$ be edible plant biomass and $H_t\ge 0$ herbivore density in generation $t=0,1,2,\dots$, and let $F(P)=Pf(P)$ be the plant growth map with per capita rate $f$. With attack parameter $a>0$, consider

$$
\text{Model I:}\quad P_{t+1}=F(P_t)e^{-aH_t},\quad H_{t+1}=P_t\big(1-e^{-aH_t}\big);\qquad
\text{Model II:}\quad P_{t+1}=F(P_t)e^{-aH_t},\quad H_{t+1}=F(P_t)\big(1-e^{-aH_t}\big),
$$

where Model I has herbivores attacking before plant growth and Model II after it. Hypothesis on the plant map, where $F'$ is the derivative of $F$ and $F'(0)$ its value at $P=0$:

- **H1:** $F(0)=0$, $F(P)>0$ and $F'(P)>0$ for $P>0$, and $F(P)\to C>0$ as $P\to\infty$ (monotone, contest-type growth).

Under H1, let $0=\bar P^0<\bar P^1<\dots<\bar P^n$ be the non-degenerate fixed points of $F$, that is, the solutions of $P=F(P)$; they alternate in stability and the largest one $\bar P^n$ is stable and attracts the plant dynamics from above.

The boundary equilibria, the equilibria with $H=0$, are $(0,0)$ and $(\bar P^i,0)$; in both models the Jacobian at $(\bar P^i,0)$ has eigenvalues $F'(\bar P^i)$ and $a\bar P^i$. The plant-only dynamics is the dynamics on the line $H=0$, where both models reduce to $P_{t+1}=F(P_t)$. An equilibrium is globally stable when it is stable and attracts every solution with $P_0\ge0$ and $H_0\ge0$, where $(P_0,H_0)$ is the initial condition.

**Theorem.** Assume H1 for Models I and II. *(Herbivore extinction.)* If $a\bar P^n<1$, then $H_t\to 0$ and every solution is attracted to the plant-only dynamics; if moreover $F'(0)<1$ and $(0,0)$ is the only boundary equilibrium, $(0,0)$ is globally stable.

## Expansion

Since $1-e^{-aH}\le aH$, for each $\epsilon>0$ the herbivore satisfies $H_{t+1}\le a(\bar P^n+\epsilon)H_t$ eventually, a geometric contraction when $a\bar P^n<1$: herbivores die out if they attack too weakly or if the plant cannot sustain enough biomass.

## Sources

- Y. Kang, D. Armbruster, *Noise and seasonal effects on the dynamics of plant-herbivore models with monotonic plant growth functions*, arXiv:1102.2279 (2011). <https://doi.org/10.48550/arXiv.1102.2279> — Theorem 4.2 (herbivore extinction), Section 4.1. Published version: International Journal of Biomathematics 04(03) (2011), 255–274, <https://doi.org/10.1142/s1793524511001234>; the locator above refers to the arXiv version.
