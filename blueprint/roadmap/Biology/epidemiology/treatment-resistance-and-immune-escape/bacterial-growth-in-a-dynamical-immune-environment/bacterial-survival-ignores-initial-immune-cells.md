# Bacterial survival ignores initial immune cells

Bacteria grow as oriented percolation on $\mathbb Z^d$ among immune cells that spread and immigrate. This page asks whether a single bacterium can survive forever, with positive probability, for the same immigration rates when immune cells start on every other site as when they start on none.

**Model.** A discrete-time particle system on $\mathbb Z^d$ ($d \ge 1$) with states $0$ (empty), $1$ (bacterium) and $2$ (immune cell), driven by independent Bernoulli variables at each time step. In one step:

- each bacterium colonizes each site $k$ with $\|k - i\|_1 \le 1$ (including its own site) with probability $p$;
- each immune cell colonizes each such neighbouring site with probability $q$;
- an immune cell immigrates at each site independently with probability $\alpha$;
- a site becomes $2$ if it receives an immune cell, otherwise $1$ if it receives a bacterium, otherwise $0$.

Here $\|z\|_1 = \sum_{j=1}^d |z_j|$ is the $\ell^1$ norm and $i$ is the site of the colonizing particle. So immune cells evolve autonomously, as subcritical oriented percolation reinforced by immigration, and form a dynamical hostile environment in which the bacteria try to grow as an oriented percolation. Let $\mathbb P_{p,q,\alpha}$ be the law of this system with parameters $p$, $q$ and $\alpha$. Let $\vec p_c(d+1)$ be the critical value of independent oriented bond percolation on $\mathbb Z^d \times \mathbb N$ with an oriented edge from $(z,n)$ to $(z',n+1)$ whenever $\|z'-z\|_1 \le 1$. Starting from one bacterium at $0$ and immune cells on $E \subset \mathbb Z^d\setminus\{0\}$, let $\tau_1^{0,E}$ be the bacterial extinction time, the first time $n \ge 0$ at which no site is occupied by bacteria ($\tau_1^{0,E} = \infty$ if there is no such time).

**Theorem.** Let $p > \vec p_c(d+1)$ (bacteria supercritical) and $q < \vec p_c(d+1)$ (immune cells subcritical without immigration). (The phase transition does not depend on the initial environment.) For every $\alpha \in [0,1]$, $\mathbb P_{p,q,\alpha}(\tau_1^{0,\mathbb Z^d\setminus\{0\}} = \infty) > 0$ if and only if $\mathbb P_{p,q,\alpha}(\tau_1^{0,\varnothing} = \infty) > 0$.

## Expansion

Independence of the initial environment holds because the immune configuration started from all sites becomes indistinguishable from the one started from none after a finite time with exponential tail.

## Sources

- Olivier Garet, Régine Marchand, "Growth of a population of bacteria in a dynamical hostile environment", arXiv (2010). Section 1, Theorem 1.1. <https://doi.org/10.48550/arXiv.1010.4618>. Published version: Advances in Applied Probability 46(3) (2014), 661–686, <https://doi.org/10.1239/aap/1409319554>; the locator above refers to the arXiv version.
