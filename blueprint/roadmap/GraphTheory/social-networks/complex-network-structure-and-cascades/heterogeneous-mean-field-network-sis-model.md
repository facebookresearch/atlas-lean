# Heterogeneous mean-field network SIS model

For a degree distribution $(p_k)_{k \ge 1}$ with finite positive mean $\langle k \rangle$ and rates $\beta, \mu > 0$, the **heterogeneous mean-field (degree-based) SIS model** evolves degree-class active fractions $\rho_k(t) \in [0, 1]$ coupled through the link-weighted prevalence $\Theta(\rho)$.

## Definition

Let $D \subset \mathbb{Z}_{\ge 1}$ be a finite nonempty set of positive degrees supporting a probability distribution $(p_k)_{k \in D}$ with positive mean $\langle k \rangle = \sum_{k \in D} k p_k > 0$, and let $\beta > 0$ (transmission rate per active link) and $\mu > 0$ (recovery rate) be constants. The **heterogeneous mean-field (HMF) SIS dynamical system** for the degree-class active fractions $\rho_k : [0, \infty) \to [0, 1]$ ($k \in D$) is the coupled ODE system

$$
\frac{d\rho_k}{dt} = -\mu\, \rho_k + \beta\, k\, (1 - \rho_k)\, \Theta(\rho) \qquad (k \in D),
$$

where the **link-weighted (excess-degree) prevalence** $\Theta(\rho) \in [0, 1]$ is

$$
\Theta(\rho) = \frac{1}{\langle k \rangle} \sum_{k \in D} k\, p_k\, \rho_k.
$$

Under the uncorrelated-network approximation, $\Theta(\rho)$ represents the probability that a randomly chosen edge leads to an active node. The state $\rho \equiv 0$ is always an equilibrium.

## Depends on

- [Excess degree distribution and generating functions](excess-degree-distribution.md)

## Proof depends on

None.

## Expansion

Derived here, not stated by the cited sources: the state space $[0, 1]^D$ is forward invariant (at $\rho_k = 0$, $\dot\rho_k \ge 0$; at $\rho_k = 1$, $\dot\rho_k = -\mu < 0$).

## Sources

- R. Pastor-Satorras and A. Vespignani, ["Epidemic spreading in scale-free networks"](https://doi.org/10.1103/PhysRevLett.86.3200), *Physical Review Letters* 86 (2001), no. 14, 3200–3203, Equations (1)–(3).
- R. Pastor-Satorras, C. Castellano, P. Van Mieghem, and A. Vespignani, ["Epidemic processes in complex networks"](https://doi.org/10.1103/RevModPhys.87.925), *Reviews of Modern Physics* 87 (2015), no. 3, 925–979, Section III.B.
