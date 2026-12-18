# Sattenspiel–Dietz structured epidemic model with geographic mobility

In a mobility model where residents of each region make temporary trips and return home, the distribution of residents among regions converges to a unique globally stable equilibrium with explicit trip fractions, which then determines the effective inter-regional contact structure.

Let region $i$ have $N_i>0$ residents, who leave home at rate $\sigma_i>0$, travel to region $j\ne i$ with probability $\nu_{ij}\ge 0$, $\sum_{j\ne i}\nu_{ij}=1$, and return from $j$ at rate $\rho_{ij}>0$. Let $N_{ij}(t)$ be residents of $i$ present in $j\ne i$ and $N_{ii}(t)=N_i-\sum_{j\ne i}N_{ij}(t)$ those at home, with $\dot N_{ij}=\sigma_i\nu_{ij}N_{ii}-\rho_{ij}N_{ij}$ for $j\ne i$.

**Theorem (Sattenspiel and Dietz, 1995).** Under the hypotheses above, every solution converges to the unique equilibrium

$$
N_{ii}^*=\frac{N_i}{1+\sigma_i\sum_{k\ne i}\nu_{ik}/\rho_{ik}},\qquad N_{ij}^*=\frac{\sigma_i\nu_{ij}}{\rho_{ij}}\,N_{ii}^*\quad(j\ne i),
$$

and the epidemic dynamics at this equilibrium couple regional epidemics through contact rates proportional to the numbers $N_{ij}^*$ of visitors present in each region.

## Depends on

None.

## Proof depends on

- [Perron root of an irreducible Metzler matrix](../../../../LinearAlgebra/special-matrices/m-matrices-and-hurwitz-stability/exists-perron.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Home-region and current-region state variables and the linear travel subsystem.
2. Explicit equilibrium from conservation of residents and its global asymptotic stability.
3. Effective inter-regional contact rates for the coupled epidemic model.

## Sources

- [L. Sattenspiel and K. Dietz, *A structured epidemic model incorporating geographic mobility among regions*, Mathematical Biosciences 128 (1995), 71-91](https://doi.org/10.1016/0025-5564(94)00068-B)
