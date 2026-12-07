# Constant-fitness three-strategy fixation bounds

This page considers the Moran process with three types A, B and C whose fitnesses do not depend on the population composition. It bounds their fixation probabilities in terms of the fixation probabilities of two-type populations.

**Model.** A population of fixed size $N$ contains $i$ individuals of type A, $j$ of type B and $N-i-j$ of type C, with state space $\Lambda_N=\{(i,j):i,j\ge0,\ i+j\le N\}$. The types A, B and C have constant fitnesses $f$, $g$ and $h$. In each Moran step one individual is chosen to reproduce with probability proportional to its fitness (an A with probability $if/(if+jg+(N-i-j)h)$) and its offspring replaces a uniformly chosen individual. Let $Z^+_{ij}$ and $Z^-_{ij}$ be the probabilities that the number of A individuals goes up or down by one in a step. Let $\alpha_{ij}$, $\beta_{ij}$ and $\gamma_{ij}$ be the probabilities that A, B and C, respectively, eventually fix, starting from $(i,j)$.

**Theorem.** If the fitnesses are constants $f>g>h>0$ for A, B, C, then, for all $(i,j)\in\Lambda_N$,

$$\frac{1-(f/g)^{-i}}{1-(f/g)^{-N}}\le\alpha_{ij}\le\frac{1-(f/h)^{-i}}{1-(f/h)^{-N}},$$

with analogous bounds for $\beta_{ij}$ and $\gamma_{ij}$.

## Expansion

With constant fitnesses, the ratio $Z^+_{ij}/Z^-_{ij}$ is a fitness-weighted average of $f/g$ and $f/h$, so the two-type Moran formulas give the bounds.

## Depends on

None.

## Proof depends on

- [Fixation probability of the Moran process](../../../../population-genetics/moran-model/eq-moran-fixation.md)
- [Coupling lower bound for three-strategy fixation](coupling-lower-bound-for-three-strategy-fixation.md)
- [Coupling upper bound for three-strategy fixation](coupling-upper-bound-for-three-strategy-fixation.md)
- [Common extremizer of A-step probabilities](common-extremizer-of-a-step-probabilities.md)

## Sources

- Eliza M. Ferreira, Armando G. M. Neves, "Fixation probabilities for the Moran process with three or more strategies: general and coupling results", arXiv:1811.09552: Theorem 4. <https://doi.org/10.48550/arXiv.1811.09552> Published version: Journal of Mathematical Biology 81 (2020) 277–314, <https://doi.org/10.1007/s00285-020-01510-0>.
