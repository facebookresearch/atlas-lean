# Small open economy with internal geography

Locations are indexed by their distance $\ell \in [0, \bar\ell]$ to the nearest international gate (port), the ports being $\ell = 0$; $\lambda(\ell)$ is the land at distance $\ell$, with national land normalized to $1$. Two industries $i \in \{X, M\}$ face iceberg costs: of each unit of $i$ shipped from a port to the rest of the world (RoW), $e^{-\tau_0^i}$ arrives, and within the country costs are $\tau_1^i$ per unit of distance; $\tau_j = \frac12(\tau_j^X + \tau_j^M)$ for $j = 0, 1$.

- **Factors and preferences.** Workers, of national endowment $N$, are mobile and choose where to live; land is immobile and owned by landlords. A worker at $\ell$ has indirect utility $u(\ell) = w(\ell)/E(\ell)$ with cost-of-living index $E(\ell) = P_M(\ell) e(p(\ell))$, where $p(\ell) = P_X(\ell)/P_M(\ell)$ and $e$ is increasing and concave (homothetic preferences).
- **Technology.** In each industry one unit of land and $n_i(\ell)$ workers produce $q_i = \kappa \, n_i(\ell)^{1-\alpha}/a_i(\ell)$, with common land intensity $\alpha \in (0, 1)$, normalization constant $\kappa = \alpha^{-\alpha}(1 - \alpha)^{-(1-\alpha)}$ and unit costs $a_i(\ell) > 0$ with $a_X(\ell)/a_M(\ell) = a$ the same at every location; profits per unit of land are $\pi_i(\ell)$ ${}= \max_{n_i} \{P_i(\ell) q_i(n_i) - w(\ell) n_i - r(\ell)\}$.
- **Local equilibrium** at $\ell$, given prices and the national real wage $u^*$: population density $n(\ell)$, labor demands, land uses $\lambda_i(\ell)$ and factor prices with $u(\ell) \le u^*$ (equality if $n(\ell) > 0$), $\pi_i(\ell) \le 0$ (equality if $\lambda_i(\ell) > 0$), land and labor market clearing, and balanced trade at $\ell$.
- **General equilibrium** of the small economy given world prices with relative price $p^*$: a real wage $u^*$ and local outcomes forming local equilibria at every $\ell$, relative prices satisfying the no-arbitrage conditions $e^{-2\tau_0} \le p(0)/p^* \le e^{2\tau_0}$ and $e^{-2\tau_1 \ell} \le p(\ell)/p(0) \le e^{2\tau_1\ell}$, and national labor-market clearing $\int_0^{\bar\ell} n(\ell) \lambda(\ell) \, d\ell = N$.

The *autarky price* is $p_A = a$.

## Expansion

Statement prerequisites:

No page: the statement is self-contained.

Proof prerequisites:

No page: a definition has no proof.

## Sources

- A. K. Coşar and P. D. Fajgelbaum, "Internal geography, international trade, and regional specialization", *American Economic Journal: Microeconomics* 8(1):24–56, 2016, <https://doi.org/10.1257/mic.20140145>: Section I (geography and trade costs, endowments, preferences (1), technology (2)–(4), Definition 1 of a local equilibrium with (6)–(9)) and Section I.B (no-arbitrage conditions (11)–(13), Definition 2 with (14), the autarky price). (Read in the published version.)
