# Five equilibrium forms under equal valuation

This page asks which shapes the Nash equilibria of a two-type social distancing game can take when both types value social interaction with each type in the same way. It also asks how the activity of the vulnerable compares with that of the non-vulnerable.

**Model.** A continuum of agents of two types, non-vulnerable ($j = 1$, mass $n_1$) and vulnerable ($j = 2$, mass $n_2$), each chooses a constant activity level $u \in [u_m, u_M]$ (fraction of time in public), where $0 \le u_m \le u_M \le 1$, for an epidemic wave $[0, T]$ with $T > 0$. With $\mu_j$ the distribution of actions of type $j$, a measure on $[u_m, u_M]$ of total mass $n_j > 0$, the probabilities $S_{ju}(t)$ and $I_{ju}(t)$ that an agent of type $j$ playing $u$ is susceptible, respectively infected, at time $t$ follow

$$
\dot S_{ju} = -r u S_{ju} I^f, \qquad \dot I_{ju} = r u S_{ju} I^f - \alpha_j I_{ju}, \qquad I^f(t) = \sum_{j=1}^2 \int u'\, I_{ju'}(t)\, \mu_j(du'),
$$

with transmission rate $r > 0$, rate $\alpha_j$ at which an infected agent of type $j$ recovers or dies, density $I^f$ of infected agents in public places, initial infected probability $0 < I_0 < 1$, $S_{ju}(0) = 1 - I_0$ and $I_{ju}(0) = I_0$; this system has a unique solution, continuous in $u$. Writing $F(\mu_1, \mu_2) = r \int_0^T I^f(t)\,dt$, an agent of type $j$ playing $u$ pays

$$
J_j(u, \mu_1, \mu_2) = G_j\Big[I_0 + (1 - I_0)\big(1 - e^{-u F}\big)\Big] - s_{j1} u \bar u_1 - s_{j2} u \bar u_2,
$$

where $0 < G_1 < G_2$ are the expected severities of infection for the two types, $\bar u_l = \frac{1}{n_l}\int u\,\mu_l(du)$ the mean action of type $l$, and $s_{jl} \ge 0$ the social benefit of interaction.

**Profiles.** Let a fraction $\tilde u_j \in [0,1]$ of type $j$ play $u_M$ and $1 - \tilde u_j$ play $u_m$, that is $\mu_j = n_j\big((1 - \tilde u_j)\,\delta_{u_m} + \tilde u_j\,\delta_{u_M}\big)$ with $\delta_u$ the Dirac measure at $u$, so $\bar u_j = u_m + (u_M - u_m)\tilde u_j$. Write $F(\tilde u_1, \tilde u_2)$ for $F(\mu_1, \mu_2)$ at these distributions, and put $\Delta_j = G_j (1 - I_0)\big(e^{-u_m F} - e^{-u_M F}\big) - (u_M - u_m)(s_{j1}\bar u_1 + s_{j2}\bar u_2)$ with $F = F(\tilde u_1, \tilde u_2)$. The profile $(\tilde u_1, \tilde u_2)$ is a Nash equilibrium, or equilibrium, if the action of every agent minimizes its cost $J_j(\cdot, \mu_1, \mu_2)$ over $[u_m, u_M]$, each agent taking $\mu_1, \mu_2$ as given, since a single agent does not change them.

**Theorem.** If $u_m < u_M$ and both types value interaction equally ($s_{11} = s_{21}$, $s_{12} = s_{22}$), every equilibrium has one of the forms $(0,0)$, $(\tilde u_1, 0)$, $(1, 0)$, $(1, \tilde u_2)$, $(1,1)$: the vulnerable never go out more than the non-vulnerable.

## Expansion

Derived here, not stated in the source: without $u_m < u_M$ the claim fails. If $u_m = u_M$, every profile $(\tilde u_1, \tilde u_2)$ describes the same distribution of actions and $\Delta_j = 0$, so by the characterization of Nash equilibria through the signs of $\Delta_j$ every profile, for instance $(\tfrac12, \tfrac12)$, is a Nash equilibrium, of none of the forms above; with $T = 0$ the same happens whenever every $s_{jl} = 0$, as then $F = 0$ and $\Delta_j = 0$. With $u_m < u_M$, the form holds: if $(\tilde u_1, \tilde u_2)$ is an equilibrium with $\tilde u_1 < 1$, the characterization gives $\Delta_1 \ge 0$; if moreover $\tilde u_2 > 0$, type $2$ puts mass $n_2 \tilde u_2 > 0$ at $u_M > 0$, so $I^f(0) \ge I_0 u_M n_2 \tilde u_2 > 0$ and $F > 0$, hence $e^{-u_m F} > e^{-u_M F}$, and $G_2 > G_1$ with equal valuation gives $\Delta_2 > 0$, which forces $\tilde u_2 = 0$, a contradiction; so $\tilde u_1 < 1$ implies $\tilde u_2 = 0$.

## Sources

- I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, "Nash Social Distancing Games with Equity Constraints: How Inequality Aversion Affects the Spread of Epidemics", arXiv:2009.00146v2 (2021): Section 3, Corollary 1. <https://doi.org/10.48550/arXiv.2009.00146> Published version: Applied Mathematics and Computation 434 (2022) 127453, <https://doi.org/10.1016/j.amc.2022.127453>.
