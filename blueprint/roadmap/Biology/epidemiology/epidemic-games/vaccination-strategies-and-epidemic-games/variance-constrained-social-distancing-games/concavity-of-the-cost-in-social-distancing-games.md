# Concavity of the cost in social distancing games

This page concerns the individual cost of an agent in a two-type social distancing game during an epidemic wave. It asks how this cost depends on the agent's own activity level, and which activity levels can minimize it when the distributions of actions of the population are fixed.

**Model.** A continuum of agents of two types, non-vulnerable ($j = 1$, mass $n_1$) and vulnerable ($j = 2$, mass $n_2$), each chooses a constant activity level $u \in [u_m, u_M]$ (fraction of time in public), where $0 \le u_m \le u_M \le 1$, for an epidemic wave $[0, T]$ with $T > 0$. With $\mu_j$ the distribution of actions of type $j$, a measure on $[u_m, u_M]$ of total mass $n_j > 0$, the probabilities $S_{ju}(t)$ and $I_{ju}(t)$ that an agent of type $j$ playing $u$ is susceptible, respectively infected, at time $t$ follow

$$
\dot S_{ju} = -r u S_{ju} I^f, \qquad \dot I_{ju} = r u S_{ju} I^f - \alpha_j I_{ju}, \qquad I^f(t) = \sum_{j=1}^2 \int u'\, I_{ju'}(t)\, \mu_j(du'),
$$

with transmission rate $r > 0$, rate $\alpha_j$ at which an infected agent of type $j$ recovers or dies, density $I^f$ of infected agents in public places, initial infected probability $0 < I_0 < 1$, $S_{ju}(0) = 1 - I_0$ and $I_{ju}(0) = I_0$; this system has a unique solution, continuous in $u$. Writing $F(\mu_1, \mu_2) = r \int_0^T I^f(t)\,dt$, an agent of type $j$ playing $u$ pays

$$
J_j(u, \mu_1, \mu_2) = G_j\Big[I_0 + (1 - I_0)\big(1 - e^{-u F}\big)\Big] - s_{j1} u \bar u_1 - s_{j2} u \bar u_2,
$$

where $0 < G_1 < G_2$ are the expected severities of infection for the two types, $\bar u_l = \frac{1}{n_l}\int u\,\mu_l(du)$ the mean action of type $l$, and $s_{jl} \ge 0$ the social benefit of interaction.

A best response of an agent of type $j$ to $(\mu_1, \mu_2)$ is an action $u \in [u_m, u_M]$ that minimizes $J_j(u, \mu_1, \mu_2)$. The agent takes $\mu_1, \mu_2$ as given, since a single agent does not change them, and $F$ stands for $F(\mu_1, \mu_2)$.

**Theorem.** For every pair $(\mu_1, \mu_2)$, $J_j$ is concave in $u$, so $u_m$ or $u_M$ is a best response; if $F > 0$, $J_j$ is strictly concave and every best response is $u_m$ or $u_M$.

## Expansion

Concavity follows from $\partial_u^2 J_j = -G_j(1 - I_0) F^2 e^{-uF} \le 0$, negative when $F > 0$.

Derived here, not stated in the source: without $F > 0$ the strict claim fails. If $u_m = 0$ and every agent plays $0$, then $I^f \equiv 0$, so $F = 0$ and $\bar u_1 = \bar u_2 = 0$, and $J_j(u) = G_j I_0$ for every $u \in [0, u_M]$: every action is a best response, and $\partial_u^2 J_j = 0$.

## Sources

- I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, "Nash Social Distancing Games with Equity Constraints: How Inequality Aversion Affects the Spread of Epidemics", arXiv:2009.00146v2 (2021): Section 2 (concavity of the individual cost and its minimizers). <https://doi.org/10.48550/arXiv.2009.00146> Published version: Applied Mathematics and Computation 434 (2022) 127453, <https://doi.org/10.1016/j.amc.2022.127453>.
