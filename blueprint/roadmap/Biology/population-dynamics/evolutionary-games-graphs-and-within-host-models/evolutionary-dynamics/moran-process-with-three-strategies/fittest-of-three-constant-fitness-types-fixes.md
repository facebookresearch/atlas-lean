# Fittest of three constant-fitness types fixes

This page considers the Moran process with three types A, B and C of constant fitnesses. It asks what happens to their fixation probabilities when the population size grows while the frequencies of the three types stay fixed.

**Model.** A population of fixed size $N$ contains $i$ individuals of type A, $j$ of type B and $N-i-j$ of type C, with state space $\Lambda_N=\{(i,j):i,j\ge0,\ i+j\le N\}$. The types A, B and C have constant fitnesses $f$, $g$ and $h$. In each Moran step one individual is chosen to reproduce with probability proportional to its fitness (an A with probability $if/(if+jg+(N-i-j)h)$) and its offspring replaces a uniformly chosen individual. Let $\alpha_{ij}$ be the probability that A eventually fixes, starting from $(i,j)$. For frequencies $x,y\ge0$ with $x+y\le1$, let $A_N(x,y)=\alpha_{[Nx],[Ny]}$, where $[z]$ is the integer closest to $z$.

**Theorem.** If the fitnesses are constants $f>g>h>0$ for A, B, C, then, at fixed positive frequencies, the fittest type fixes with probability tending to $1$ as $N\to\infty$. That is, $A_N(x,y)\to1$ for fixed $x,y>0$ with $x+y<1$.

## Depends on

None.

## Proof depends on

- [Constant-fitness three-strategy fixation bounds](constant-fitness-three-strategy-fixation-bounds.md)

## Sources

- Eliza M. Ferreira, Armando G. M. Neves, "Fixation probabilities for the Moran process with three or more strategies: general and coupling results", arXiv:1811.09552: Corollary 1. <https://doi.org/10.48550/arXiv.1811.09552> Published version: Journal of Mathematical Biology 81 (2020) 277–314, <https://doi.org/10.1007/s00285-020-01510-0>.
