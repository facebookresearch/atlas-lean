# Bernard–Redding–Schott model of heterogeneous firms and factor abundance

In each country, Home and Foreign, the endowments of skilled and unskilled labor, the wages $w_S$ and $w_L$, and total expenditure $R$ are strictly positive. Home's skilled wage is the numeraire. Two industries $i = 1, 2$ each consist of a continuum of horizontally differentiated varieties; consumers spend a constant share $\alpha_i\in(0,1)$ of $R$ on industry $i$, with $\alpha_1+\alpha_2=1$. They have CES preferences across its varieties and elasticity of substitution $\sigma = 1/(1-\rho) > 1$, the same in both industries.

- **Technology.** In industry $i$, a firm with productivity $\varphi > 0$ producing $q$ units incurs the cost $(f_i + q/\varphi)\,w_S^{\beta_i} w_L^{1-\beta_i}$, with $f_i > 0$ and $1 > \beta_1 > \beta_2 > 0$ (industry $1$ is skill intensive); it charges the price $w_S^{\beta_i}w_L^{1-\beta_i}/(\rho\varphi)$ in every market it serves.
- **Entry and exit.** Entry into industry $i$ costs $f_{ei}\,w_S^{\beta_i}w_L^{1-\beta_i}$, $f_{ei} > 0$, after which the firm draws $\varphi$ from a density $g$ on $(0, \infty)$ with distribution function $G$, common to industries and countries; a firm produces if and only if its per-period profit $\pi_i(\varphi)$ is nonnegative, and each producing firm dies with probability $\delta \in (0, 1)$ each period, so its value is $\max\{0, \pi_i(\varphi)/\delta\}$. In a steady state for industry $i$ in a given country, the death probability $\delta$ times the mass of producing firms equals the entrant flow times the survival fraction $1-G(\varphi_i^*)$. With an unbounded fringe of potential entrants and positive production in such a steady state, the expected value of entry equals its cost: $[1 - G(\varphi_i^*)]\,\bar\pi_i/\delta$ ${}= f_{ei}\,w_S^{\beta_i}w_L^{1-\beta_i}$, where $\varphi_i^*$ is the zero-profit cutoff and $\bar\pi_i$ the average profit of producing firms; this average needs $1 - G(\varphi_i^*) > 0$ and $\pi_i\,g$ integrable on $[\varphi_i^*, \infty)$.
- **Trade regimes.** Under autarky a firm's revenue $r_i(\varphi)$ is its domestic revenue; under costless free trade every producing firm sells at the same price at home and abroad and its revenue is its domestic revenue times $1 + R^F/R^H$ for Home firms and $1 + R^H/R^F$ for Foreign firms. In both regimes revenue in each market is proportional to $\varphi^{\sigma-1}$, and profit is $\pi_i(\varphi)$ ${}= r_i(\varphi)/\sigma - f_i\,w_S^{\beta_i}w_L^{1-\beta_i}$.
- **Average productivity.** When $1 - G(\varphi_i^*) > 0$ and $\int_{\varphi_i^*}^\infty \varphi^{\sigma-1}g(\varphi)\,d\varphi$ is finite,

    $$\tilde\varphi_i(\varphi_i^*) = \Bigl[\frac{1}{1 - G(\varphi_i^*)}\int_{\varphi_i^*}^\infty \varphi^{\sigma-1}g(\varphi)\,d\varphi\Bigr]^{1/(\sigma-1)}.$$

## Expansion

Statement prerequisites:

No page: the statement is self-contained.

Proof prerequisites:

No page: a definition has no proof.

## Sources

- A. B. Bernard, S. J. Redding and P. K. Schott, "Comparative advantage and heterogeneous firms", *Review of Economic Studies* 74(1):31–66, 2007, <https://doi.org/10.1111/j.1467-937X.2007.00413.x>: Section 2.1–2.2 (preferences (2), the cost function (3), pricing (4), revenue (5)–(6), entry cost (7), the productivity draw, death probability, cutoff (8), firm value (9), free entry (11), average productivity (12)), and the autarky equilibrium described in Section 3. (Read in the published version.)
