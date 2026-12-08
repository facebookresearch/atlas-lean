# Two-point deviation test for constrained GNE

This page concerns generalized Nash equilibria of variance-constrained social distancing games at pairs of action distributions where the variance bound is active. It asks whether the deviations that must be tested can be restricted to mixed strategies supported on few points.

**Model.** A continuum of agents of two types, non-vulnerable ($j = 1$, mass $n_1$) and vulnerable ($j = 2$, mass $n_2$), each chooses a constant activity level $u \in [u_m, u_M]$ (fraction of time in public), where $0 \le u_m \le u_M \le 1$, for an epidemic wave $[0, T]$ with $T > 0$. With $\mu_j$ the distribution of actions of type $j$, a measure on $[u_m, u_M]$ of total mass $n_j > 0$, the probabilities $S_{ju}(t)$ and $I_{ju}(t)$ that an agent of type $j$ playing $u$ is susceptible, respectively infected, at time $t$ follow

$$
\dot S_{ju} = -r u S_{ju} I^f, \qquad \dot I_{ju} = r u S_{ju} I^f - \alpha_j I_{ju}, \qquad I^f(t) = \sum_{j=1}^2 \int u'\, I_{ju'}(t)\, \mu_j(du'),
$$

with transmission rate $r > 0$, rate $\alpha_j$ at which an infected agent of type $j$ recovers or dies, density $I^f$ of infected agents in public places, initial infected probability $0 < I_0 < 1$, $S_{ju}(0) = 1 - I_0$ and $I_{ju}(0) = I_0$; this system has a unique solution, continuous in $u$. Writing $F(\mu_1, \mu_2) = r \int_0^T I^f(t)\,dt$, an agent of type $j$ playing $u$ pays

$$
J_j(u, \mu_1, \mu_2) = G_j\Big[I_0 + (1 - I_0)\big(1 - e^{-u F}\big)\Big] - s_{j1} u \bar u_1 - s_{j2} u \bar u_2,
$$

where $0 < G_1 < G_2$ are the expected severities of infection for the two types, $\bar u_l = \frac{1}{n_l}\int u\,\mu_l(du)$ the mean action of type $l$, and $s_{jl} \ge 0$ the social benefit of interaction.

**Variance-constrained game.** A player of type $j$ randomizes according to $\bar\mu_j = \mu_j / n_j$. The population variance of costs is

$$
V(\mu_1, \mu_2) = \frac{1}{n_1 + n_2}\sum_{l=1}^2 \int \big(J_l(u, \mu_1, \mu_2) - \bar J\big)^2\,\mu_l(du), \qquad \bar J = \frac{1}{n_1 + n_2}\sum_{l=1}^2 \int J_l(u, \mu_1, \mu_2)\,\mu_l(du),
$$

and the players impose a shared bound $V(\mu_1, \mu_2) \le C$ on it, with $C$ a constant. Write $\mu_{-j}$ for the distribution of actions of the type other than $j$. Consider deviations of a vanishing mass $\varepsilon$ of type-$j$ players to a mixed strategy $\bar\mu'_j$, a probability measure on $[u_m, u_M]$, under which $\mu_j$ becomes $\mu_j + \varepsilon\,\delta\mu_j$ with $\delta\mu_j = \bar\mu'_j - \bar\mu_j$: the cost change is $\mathcal{K}^j \delta\mu_j = \int J_j(u', \mu_1, \mu_2)\,\delta\mu_j(du')$, and the variance change is the directional derivative $\mathcal{L}^j \delta\mu_j = \lim_{\varepsilon \to 0} \big(V(\mu_j + \varepsilon\,\delta\mu_j, \mu_{-j}) - V(\mu_j, \mu_{-j})\big)/\varepsilon$ of $V$ along $\delta\mu_j$. The pair $(\mu_1, \mu_2)$ is a generalized Nash equilibrium (GNE) if either (i) $V < C$ and $\mathcal{K}^j \delta\mu_j \ge 0$ for every $j$ and every such $\delta\mu_j$, or (ii) $V = C$ and, for every $j$ and every such $\delta\mu_j$, $\mathcal{K}^j \delta\mu_j < 0$ implies $\mathcal{L}^j \delta\mu_j > 0$. It is variance-stationary if, for some $j$, $\mathcal{L}^j \delta\mu_j \ge 0$ for every such $\delta\mu_j$.

With $\delta_u$ the Dirac measure at $u$, put $g^{\mathcal K}_j(u)=\mathcal K^j(\delta_u-\bar\mu_j)$ and $g^{\mathcal L}_j(u)=\mathcal L^j(\delta_u-\bar\mu_j)$ for $u \in [u_m, u_M]$.

**Theorem.** For pairs on the constraint boundary it suffices to test deviations supported on at most two points: a non-variance-stationary pair with $V = C$ is a GNE iff for all $u', u'' \in [u_m, u_M]$, $\rho \in [0,1]$ and $j$, $\rho g^{\mathcal K}_j(u') + (1-\rho) g^{\mathcal K}_j(u'') < 0$ implies $\rho g^{\mathcal L}_j(u') + (1-\rho) g^{\mathcal L}_j(u'') \ge 0$.

## Expansion

The two-point reduction holds because the deviation test involves only two linear functionals of $\delta\mu_j$.

## Sources

- I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, "Nash Social Distancing Games with Equity Constraints: How Inequality Aversion Affects the Spread of Epidemics", arXiv:2009.00146v2 (2021): Section 4, Corollary 4 (with Proposition 3). <https://doi.org/10.48550/arXiv.2009.00146> Published version: Applied Mathematics and Computation 434 (2022) 127453, <https://doi.org/10.1016/j.amc.2022.127453>.
