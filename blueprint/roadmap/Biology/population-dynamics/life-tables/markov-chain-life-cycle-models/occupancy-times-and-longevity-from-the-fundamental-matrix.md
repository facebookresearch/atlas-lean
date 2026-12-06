# Occupancy times from the fundamental matrix

**Setting.** A life cycle with $s$ living stages (for example pre-breeder, successful breeder, failed breeder, non-breeder) and an absorbing state, death, is an absorbing Markov chain. Let $U$ be the $s \times s$ transient matrix, $U_{ij} \ge 0$ the probability that a living individual in stage $j$ is alive and in stage $i$ one time step later, so that each column of $U$ sums to at most $1$, and let $U$ have spectral radius $< 1$.

**Proposition.** The *fundamental matrix* $N = (I - U)^{-1}$ exists, and $N_{ij}$ is the expected number of time steps spent in stage $i$ by an individual starting in stage $j$.

## Expansion

$N = \sum_{t \ge 0} U^t$, and $(U^t)_{ij}$ is the probability that an individual starting in stage $j$ is in stage $i$ at time $t$; summing over $t$ gives the expected number of time steps in stage $i$.

Proof prerequisites:

- [Invertibility of $1 - U$](../../../../LinearAlgebra/special-matrices/m-matrices-and-hurwitz-stability/nonsingular-m-matrices/is-unit-one-sub-of-spectral-radius-lt-on.md)
- [Neumann series](../../../../LinearAlgebra/special-matrices/m-matrices-and-hurwitz-stability/nonsingular-m-matrices/inv-one-sub-nonneg.md)

## Sources

- S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell, "Interacting effects of unobserved heterogeneity and individual stochasticity in the life history of the southern fulmar", *Journal of Animal Ecology* (2018), Section 3.4.1, "Longevity and stage occupancy", Eq. (4). <https://doi.org/10.1111/1365-2656.12752> (PMC5765524). The paper credits the formula to H. Caswell, *Matrix Population Models*, 2nd ed. (2001), H. Caswell, "Applications of Markov chains in demography" (2006), and H. Caswell, "Stage, age and individual stochasticity in demography", *Oikos* 118 (2009).
