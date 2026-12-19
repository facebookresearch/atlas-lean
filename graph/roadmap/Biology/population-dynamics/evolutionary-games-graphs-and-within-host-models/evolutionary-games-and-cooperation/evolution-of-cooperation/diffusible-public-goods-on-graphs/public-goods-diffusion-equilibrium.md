# Public-goods diffusion equilibrium on a weighted graph

Let $V$ be a finite set of vertices, possibly empty, $e=(e_{ij})_{i,j\in V}$ any real matrix, and $\lambda$ any real parameter. Write $s=(s_i)_{i\in V}$ for the vector of production rates and $\psi=(\psi_i)_{i\in V}$ for the concentration vector, both real and without sign restrictions. With utilization at unit rate, define the rate of change at $\psi$ by

$$\dot{\psi}_i = s_i - \psi_i - \lambda \psi_i + \lambda \sum_{j \in V} e_{ji} \psi_j .$$

**Stationary state.** The stationary state $\psi^{*}(e, \lambda, s)$ is the solution of the stationary equations

$$(1 + \lambda)\, \psi_i = s_i + \lambda \sum_{j \in V} e_{ji}\, \psi_j \qquad (i \in V),$$

when they have exactly one solution, and the zero vector otherwise. The definition applies to every real matrix $e$, every real $\lambda$ and every real vector $s$.

**Retention fractions.** For a vertex $i$, let $\mathbf{1}_i$ be the state in which $i$ is the only cooperator ($1$ at $i$, $0$ elsewhere) and $\psi = \psi^{*}(e, \lambda, \mathbf{1}_i)$. The retention fractions of $i$ are

$$\phi_0 = \psi_i, \qquad \phi_1 = \sum_{j \in V} e_{ij}\, \psi_j,$$

the concentration at the producer and the sum of concentrations weighted by its outgoing weights, respectively.

## Remarks

For $\lambda > 0$ and nonnegative symmetric weights with $e_{ii} = 0$ and $\sum_j e_{ij} = 1$ at every vertex, on a connected graph with an edge wherever $e_{ij}>0$, whose weight-preserving permutations take any vertex to any other (two consequences of the source's bi-transitivity), [Public-goods diffusion on a weighted graph: stationary state and retention fractions](../../stationary-state-spec.md) states that the stationary equations have exactly one solution, given by a Neumann series, the identity $(1 + \lambda)\phi_0 = 1 + \lambda\phi_1$, that $\phi_0$ and $\phi_1$ do not depend on the vertex, their limits as $\lambda \to 0$ from above and as $\lambda \to \infty$, and the decay formula: with decay at rate $d \ge 0$, the stationary vector is $(1+d)^{-1}\psi^*(e,\lambda/(1+d),s)$.

## Sources

- B. Allen, J. Gore and M. A. Nowak, "Spatial dilemmas of diffusible public goods", eLife 2 (2013), e01169, Model and Results (Eq. (1), Eq. (3), definitions of $\phi_0, \phi_1$) and Materials and methods (Eq. (3), 'Decay of the public good'), <https://doi.org/10.7554/elife.01169>, PMCID PMC3865686.

In the source, the weights are diffusion frequencies, $\lambda$ is positive, and $s_i$ is $1$ for a cooperator and $0$ for a defector. The definition above extends the stationary equations to unrestricted real data, with the zero-vector fallback when there is no unique solution.
