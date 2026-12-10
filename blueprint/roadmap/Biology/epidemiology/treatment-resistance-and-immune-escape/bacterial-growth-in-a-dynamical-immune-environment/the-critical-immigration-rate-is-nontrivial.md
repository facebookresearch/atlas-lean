# The critical immigration rate is nontrivial

Bacteria grow as oriented percolation on $\mathbb Z^d$ among immune cells that spread and immigrate at rate $\alpha$. Survival of a single bacterium started without immune cells defines a critical immigration rate. This page asks where that rate lies in $[0,1]$.

**Model.** A discrete-time particle system on $\mathbb Z^d$ ($d \ge 1$) with states $0$ (empty), $1$ (bacterium) and $2$ (immune cell), driven by independent Bernoulli variables at each time step. In one step:

- each bacterium colonizes each site $k$ with $\|k - i\|_1 \le 1$ (including its own site) with probability $p$;
- each immune cell colonizes each such neighbouring site with probability $q$;
- an immune cell immigrates at each site independently with probability $\alpha$;
- a site becomes $2$ if it receives an immune cell, otherwise $1$ if it receives a bacterium, otherwise $0$.

Here $\|z\|_1 = \sum_{j=1}^d |z_j|$ is the $\ell^1$ norm and $i$ is the site of the colonizing particle. So immune cells evolve autonomously, as subcritical oriented percolation reinforced by immigration, and form a dynamical hostile environment in which the bacteria try to grow as an oriented percolation. Let $\mathbb P_{p,q,\alpha}$ be the law of this system with parameters $p$, $q$ and $\alpha$. Let $\vec p_c(d+1)$ be the critical value of independent oriented bond percolation on $\mathbb Z^d \times \mathbb N$ with an oriented edge from $(z,n)$ to $(z',n+1)$ whenever $\|z'-z\|_1 \le 1$. Starting from one bacterium at $0$ and no immune cells, let $\tau_1^{0,\varnothing}$ be the bacterial extinction time, the first time $n \ge 0$ at which no site is occupied by bacteria ($\tau_1^{0,\varnothing} = \infty$ if there is no such time). The critical immigration rate is

$$\alpha_c(p,q) = \sup\{\alpha \ge 0 : \mathbb P_{p,q,\alpha}(\tau_1^{0,\varnothing} = \infty) > 0\}.$$

**Theorem.** Let $p > \vec p_c(d+1)$ (bacteria supercritical) and $q < \vec p_c(d+1)$ (immune cells subcritical without immigration). Then $0 < \alpha_c(p,q) < 1$.

## Expansion

The bacteria see the oriented graph with every space-time site removed that is reached by an immune cluster. Since immune clusters are subcritical, they are small and decorrelate exponentially fast, so the bacteria perform a dependent oriented percolation with unbounded but exponentially decaying dependence. A Liggett–Schonmann–Stacey domination argument, applied after renormalization into space-time blocks, shows that such a field dominates a supercritical independent percolation once the density of erased sites is small, that is, $\alpha$ small.

## Sources

- Olivier Garet, Régine Marchand, "Growth of a population of bacteria in a dynamical hostile environment", arXiv (2010). Section 1, Theorem 1.2 (first assertion) and the definition of $\alpha_c(p,q)$ just before it. <https://doi.org/10.48550/arXiv.1010.4618>. Published version: Advances in Applied Probability 46(3) (2014), 661–686, <https://doi.org/10.1239/aap/1409319554>; the locator above refers to the arXiv version.
