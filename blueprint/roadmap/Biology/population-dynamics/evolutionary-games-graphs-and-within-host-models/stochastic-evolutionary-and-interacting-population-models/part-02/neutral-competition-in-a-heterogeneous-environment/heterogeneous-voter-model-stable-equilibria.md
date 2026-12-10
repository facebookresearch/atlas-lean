# Heterogeneous voter model: stable equilibria

This page is about the deterministic mean-field limit of a two-species voter model with quenched habitat preferences. It asks which equilibria of that limit system are stable, depending on the habitat bias $q$ and the preference parameter $\rho$.

**Model.** $N$ sites each hold one of two species, $\eta_i \in \{0,1\}$. The environment is a quenched i.i.d. field $h_1, \dots, h_N \in \{0,1\}$ with $\mathbb P(h_i = 1) = q \in (0,1)$, giving each site a preferred species; fix $\rho \in [0,1]$. At rate $1$ each site $i$ picks a uniformly random site $j$; if $\eta_j = h_i$ it copies $\eta_j$, and if $\eta_j \ne h_i$ it copies $\eta_j$ only with probability $\rho$. Track the macroscopic order parameters

$$m_N^+ = \frac1N\sum_{i} h_i\eta_i, \qquad m_N^- = \frac1N\sum_i (1-h_i)\eta_i,$$

the fractions of sites occupied by species $1$ in habitats preferring $1$ and $0$, respectively.

**Limit system.** As $N \to \infty$, $(m_N^+, m_N^-)$ follows the limit system on $[0,q] \times [0,1-q]$

$$\dot m^+ = -\rho\,m^+(1 - m^- - m^+) + (q - m^+)(m^+ + m^-), \qquad \dot m^- = -m^-(1 - m^- - m^+) + \rho\,(1 - q - m^-)(m^+ + m^-).$$

Its equilibria $(0,0)$ and $(q, 1-q)$ are the absorbing states, in which all sites hold species $0$ or all sites hold species $1$. The state $(q,1-q)$ is the monodominance state of species $1$. For $\rho < 1$ the system has a third equilibrium, the coexistence equilibrium

$$\mathbf e_\rho = \left( \frac{q(1+\rho)-\rho}{(1+\rho)(1-\rho)},\ \rho\,\frac{q(1+\rho)-\rho}{(1+\rho)(1-\rho)} \right),$$

which lies in $[0,q] \times [0,1-q]$ if and only if $\rho < \frac{1-q}{q}$. An equilibrium attracts an initial condition when the solution started there converges to it.

**Proposition.** Let $q \ge 1/2$. If $\frac{1-q}{q} < \rho < 1$ the monodominance state $(q, 1-q)$ (all sites species $1$) attracts every initial condition except $(0,0)$, which is unstable. If $\rho < \frac{1-q}{q}$, both absorbing states $(q,1-q)$ and $(0,0)$ are unstable, and the coexistence equilibrium $\mathbf e_\rho$ is stable and attracts all initial conditions except the two absorbing states. For $q = 1/2$ only the second regime occurs.

## Sources

- Claudio Borile, Paolo Dai Pra, Markus Fischer, Marco Formentin, "Time to absorption for a heterogeneous neutral competition model", arXiv (2013). Section 2, discussion after Theorem 1. <https://doi.org/10.48550/arXiv.1311.4368>. Published version: Journal of Statistical Physics 156(1) (2014), 119–130, <https://doi.org/10.1007/s10955-014-0989-8>; the locator refers to the arXiv version.
