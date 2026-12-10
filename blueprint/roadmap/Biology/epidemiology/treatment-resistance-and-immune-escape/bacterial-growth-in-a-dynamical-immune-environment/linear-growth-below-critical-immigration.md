# Linear growth below critical immigration

Bacteria grow as oriented percolation on $\mathbb Z^d$ among immune cells that spread and immigrate at rate $\alpha$. For rates below the critical one, this page asks whether one bacterium survives whatever the initial immune cells, how fast a surviving infection reaches distant sites, and how fast a dying one dies.

**Model.** A discrete-time particle system on $\mathbb Z^d$ ($d \ge 1$) with states $0$ (empty), $1$ (bacterium) and $2$ (immune cell), driven by independent Bernoulli variables at each time step. In one step:

- each bacterium colonizes each site $k$ with $\|k - i\|_1 \le 1$ (including its own site) with probability $p$;
- each immune cell colonizes each such neighbouring site with probability $q$;
- an immune cell immigrates at each site independently with probability $\alpha$;
- a site becomes $2$ if it receives an immune cell, otherwise $1$ if it receives a bacterium, otherwise $0$.

Here $\|z\|_1 = \sum_{j=1}^d |z_j|$ is the $\ell^1$ norm and $i$ is the site of the colonizing particle. So immune cells evolve autonomously, as subcritical oriented percolation reinforced by immigration, and form a dynamical hostile environment in which the bacteria try to grow as an oriented percolation. Let $\mathbb P_{p,q,\alpha}$ be the law of this system with parameters $p$, $q$ and $\alpha$, and write $\mathbb P$ for $\mathbb P_{p,q,\alpha}$ when the parameters are fixed. Let $\vec p_c(d+1)$ be the critical value of independent oriented bond percolation on $\mathbb Z^d \times \mathbb N$ with an oriented edge from $(z,n)$ to $(z',n+1)$ whenever $\|z'-z\|_1 \le 1$. Starting from one bacterium at $0$ and immune cells on $E \subset \mathbb Z^d\setminus\{0\}$, let $\tau_1^{0,E}$ be the bacterial extinction time, the first time $n \ge 0$ at which no site is occupied by bacteria ($\tau_1^{0,E} = \infty$ if there is no such time), and $t_1^{0,E}(x)$ the first time site $x$ is occupied by bacteria. The critical immigration rate is

$$\alpha_c(p,q) = \sup\{\alpha \ge 0 : \mathbb P_{p,q,\alpha}(\tau_1^{0,\varnothing} = \infty) > 0\}.$$

**Theorem.** Let $p > \vec p_c(d+1)$ (bacteria supercritical) and $q < \vec p_c(d+1)$ (immune cells subcritical without immigration). (Linear growth.) For every $\alpha < \alpha_c(p,q)$ there are constants $A, B, C > 0$ such that for all $E \subset \mathbb Z^d\setminus\{0\}$, $x \in \mathbb Z^d$ and $t > 0$:
$$\mathbb P\bigl(\tau_1^{0,E} = \infty\bigr) > 0, \qquad \mathbb P\bigl(\tau_1^{0,E} = \infty,\ t_1^{0,E}(x) \ge C\|x\|_1 + t\bigr) \le Ae^{-Bt}, \qquad \mathbb P\bigl(t < \tau_1^{0,E} < \infty\bigr) \le Ae^{-Bt}.$$

So, as long as immune immigration is below the critical rate, an infection that survives spreads at a linear speed, as in the absence of immune cells, and an infection that dies out does so quickly.

## Expansion

The bacteria see the oriented graph with every space-time site removed that is reached by an immune cluster. Since immune clusters are subcritical, they are small and decorrelate exponentially fast, so the bacteria perform a dependent oriented percolation with unbounded but exponentially decaying dependence. Linear growth on survival uses restart arguments adapted to the renormalized, non-Markovian block process.

## Sources

- Olivier Garet, Régine Marchand, "Growth of a population of bacteria in a dynamical hostile environment", arXiv (2010). Section 1, Theorem 1.2 (second assertion, the three estimates for $\alpha < \alpha_c(p,q)$). <https://doi.org/10.48550/arXiv.1010.4618>. Published version: Advances in Applied Probability 46(3) (2014), 661–686, <https://doi.org/10.1239/aap/1409319554>; the locator above refers to the arXiv version.
