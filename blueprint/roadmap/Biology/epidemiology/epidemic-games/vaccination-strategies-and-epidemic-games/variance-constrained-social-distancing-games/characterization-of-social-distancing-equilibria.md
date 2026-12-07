# Characterization of social distancing equilibria

This page asks when a population of non-vulnerable and vulnerable agents, each playing the lowest or the highest allowed activity level during an epidemic wave, is in Nash equilibrium. The answer is given in terms of the cost difference between the two levels for each type.

**Model.** A continuum of agents of two types, non-vulnerable ($j = 1$, mass $n_1$) and vulnerable ($j = 2$, mass $n_2$), each chooses a constant activity level $u \in [u_m, u_M]$ (fraction of time in public), where $0 \le u_m \le u_M \le 1$, for an epidemic wave $[0, T]$ with $T > 0$. With $\mu_j$ the distribution of actions of type $j$, a measure on $[u_m, u_M]$ of total mass $n_j > 0$, the probabilities $S_{ju}(t)$ and $I_{ju}(t)$ that an agent of type $j$ playing $u$ is susceptible, respectively infected, at time $t$ follow

$$
\dot S_{ju} = -r u S_{ju} I^f, \qquad \dot I_{ju} = r u S_{ju} I^f - \alpha_j I_{ju}, \qquad I^f(t) = \sum_{j=1}^2 \int u'\, I_{ju'}(t)\, \mu_j(du'),
$$

with transmission rate $r > 0$, rate $\alpha_j$ at which an infected agent of type $j$ recovers or dies, density $I^f$ of infected agents in public places, initial infected probability $0 < I_0 < 1$, $S_{ju}(0) = 1 - I_0$ and $I_{ju}(0) = I_0$; this system has a unique solution, continuous in $u$. Writing $F(\mu_1, \mu_2) = r \int_0^T I^f(t)\,dt$, an agent of type $j$ playing $u$ pays

$$
J_j(u, \mu_1, \mu_2) = G_j\Big[I_0 + (1 - I_0)\big(1 - e^{-u F}\big)\Big] - s_{j1} u \bar u_1 - s_{j2} u \bar u_2,
$$

where $0 < G_1 < G_2$ are the expected severities of infection for the two types, $\bar u_l = \frac{1}{n_l}\int u\,\mu_l(du)$ the mean action of type $l$, and $s_{jl} \ge 0$ the social benefit of interaction.

**Profiles.** Let a fraction $\tilde u_j \in [0,1]$ of type $j$ play $u_M$ and $1 - \tilde u_j$ play $u_m$, that is $\mu_j = n_j\big((1 - \tilde u_j)\,\delta_{u_m} + \tilde u_j\,\delta_{u_M}\big)$ with $\delta_u$ the Dirac measure at $u$, so $\bar u_j = u_m + (u_M - u_m)\tilde u_j$. Write $F(\tilde u_1, \tilde u_2)$ for $F(\mu_1, \mu_2)$ at these distributions, and put $\Delta_j = G_j (1 - I_0)\big(e^{-u_m F} - e^{-u_M F}\big) - (u_M - u_m)(s_{j1}\bar u_1 + s_{j2}\bar u_2)$ with $F = F(\tilde u_1, \tilde u_2)$. The profile $(\tilde u_1, \tilde u_2)$ is a Nash equilibrium if the action of every agent minimizes its cost $J_j(\cdot, \mu_1, \mu_2)$ over $[u_m, u_M]$, each agent taking $\mu_1, \mu_2$ as given, since a single agent does not change them.

**Theorem.** A profile $(\tilde u_1, \tilde u_2)$ is a Nash equilibrium iff for each $j$: $\Delta_j = 0$ if $0 < \tilde u_j < 1$; $\Delta_j \ge 0$ if $\tilde u_j = 0$; $\Delta_j \le 0$ if $\tilde u_j = 1$.

## Expansion

The conditions on $\Delta_j = J_j(u_M) - J_j(u_m)$ say that mixing types are indifferent and pure types weakly prefer their action.

## Sources

- I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, "Nash Social Distancing Games with Equity Constraints: How Inequality Aversion Affects the Spread of Epidemics", arXiv:2009.00146v2 (2021): Section 3, Proposition 2. <https://doi.org/10.48550/arXiv.2009.00146> Published version: Applied Mathematics and Computation 434 (2022) 127453, <https://doi.org/10.1016/j.amc.2022.127453>.
