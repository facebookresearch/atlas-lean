# Heterogeneous voter model: law of large numbers

This page is about a two-species voter model in which every site has a fixed, randomly drawn habitat preference. It asks how the fractions of species $1$ in the two habitat types change on time scales of order one as the number $N$ of sites grows.

**Model.** $N$ sites each hold one of two species, $\eta_i \in \{0,1\}$. The environment is a quenched i.i.d. field $h_1, \dots, h_N \in \{0,1\}$ with $\mathbb P(h_i = 1) = q \in (0,1)$, giving each site a preferred species; fix $\rho \in [0,1]$. At rate $1$ each site $i$ picks a uniformly random site $j$; if $\eta_j = h_i$ it copies $\eta_j$, and if $\eta_j \ne h_i$ it copies $\eta_j$ only with probability $\rho$. For $\rho = 1$ this is the neutral voter (Moran) model. Track the macroscopic order parameters

$$m_N^+ = \frac1N\sum_{i} h_i\eta_i, \qquad m_N^- = \frac1N\sum_i (1-h_i)\eta_i,$$

the fractions of sites occupied by species $1$ in habitats preferring $1$ and $0$, respectively. $m_N^\pm(t)$ is their value at time $t$, and $\bar m^\pm$ are non-random numbers.

**Theorem.** If $m_N^\pm(0) \to \bar m^\pm$ in probability with $(\bar m^+, \bar m^-) \in [0,q] \times [0,1-q]$, then $(m_N^+(t), m_N^-(t))$ converges in distribution to the solution of

$$\dot m^+ = -\rho\,m^+(1 - m^- - m^+) + (q - m^+)(m^+ + m^-), \qquad \dot m^- = -m^-(1 - m^- - m^+) + \rho\,(1 - q - m^-)(m^+ + m^-)$$

with initial condition $m^\pm(0) = \bar m^\pm$.

## Expansion

The pair $(m^+_N, m^-_N)$ is a density-dependent jump Markov process with increments $\pm 1/N$ in each coordinate. From $(x,y)$, $x$ increases at rate $N(q-x)(x+y)$ and decreases at rate $N\rho x(1-x-y)$, and $y$ increases at rate $N\rho(1-q-y)(x+y)$ and decreases at rate $Ny(1-x-y)$. Kurtz's theorem gives the ODE limit, the quenched environment entering only through the law of large numbers for $\sum_i h_i/N$.

## Sources

- Claudio Borile, Paolo Dai Pra, Markus Fischer, Marco Formentin, "Time to absorption for a heterogeneous neutral competition model", arXiv (2013). Section 2, Theorem 1. <https://doi.org/10.48550/arXiv.1311.4368>. Published version: Journal of Statistical Physics 156(1) (2014), 119–130, <https://doi.org/10.1007/s10955-014-0989-8>; the locator refers to the arXiv version.
