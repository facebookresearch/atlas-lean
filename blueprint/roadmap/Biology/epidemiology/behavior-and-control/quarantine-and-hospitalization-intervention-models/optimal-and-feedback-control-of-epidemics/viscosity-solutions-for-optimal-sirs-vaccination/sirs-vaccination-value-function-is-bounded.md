# SIRS vaccination value function is bounded

This page concerns the value function of a social planner who chooses a vaccination rate to minimize the discounted social cost of an SIRS epidemic. It asks whether that minimal cost is a finite, well-behaved function of the initial susceptible and infected fractions.

Let $\beta, \gamma, \eta > 0$ (infection, recovery and immunity-loss rates) and let the vaccination rate $u(\cdot)$ take values in $U = [0,\overline{U}]$. An admissible control is a measurable $u : [0,\infty) \to U$. Normalized susceptible and infected fractions evolve by the SIRS dynamics with $R = 1 - S - I$,

$$S' = -\beta S I - u S + \eta(1 - S - I), \qquad I' = \beta S I - \gamma I,$$

on $\mathcal{M} = \{(s,i) \in (0,1)^2 : s + i < 1\}$, which is invariant. $(S^{x,u}, I^{x,u})$ denotes the trajectory of an admissible control $u$ started at $x = (s,i) \in \mathcal{M}$. A social planner minimizes $\int_0^\infty e^{-rt} C(S(t), I(t), u(t))\,dt$ with discount $r > 0$, where the running cost $C : \mathcal{M} \times U \to [0,\infty)$ is continuous and bounded. For $x = (s,i) \in \mathcal{M}$, let $J(s,i;u) = \int_0^\infty e^{-rt} C(S^{x,u}(t), I^{x,u}(t), u(t))\,dt$ be the discounted cost of $u$ from $(s,i)$. The value function is $V(x) = \inf_u J(s,i;u)$, where the infimum is over admissible controls; $V$ is well defined when this infimum is a finite real number at every $x \in \mathcal{M}$.

**Proposition.** $V$ is well defined, non-negative, bounded on $\mathcal{M}$.

## Sources

- Salvatore Federico, Giorgio Ferrari, Maria-Laura Torrente, "Optimal vaccination in a SIRS epidemic model", Economic Theory 77 (2024), 49–74, <https://doi.org/10.1007/s00199-022-01475-9>. Published version of arXiv:2206.03284, cited next; locators there refer to the arXiv version.
- Salvatore Federico, Giorgio Ferrari, Maria-Laura Torrente, "Optimal Vaccination in a SIRS Epidemic Model", arXiv (2022). Proposition 2.2. <https://doi.org/10.48550/arXiv.2206.03284>
