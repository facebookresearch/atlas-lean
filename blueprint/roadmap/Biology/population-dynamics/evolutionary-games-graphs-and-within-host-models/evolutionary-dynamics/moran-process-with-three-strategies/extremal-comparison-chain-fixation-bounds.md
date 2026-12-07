# Extremal comparison chain fixation bounds

This page gives explicit birth–death comparison chains for the fixation probability of type A in the Moran process with three strategies. The chains are built from the extreme values, over the number of B individuals, of the probabilities that the number of A individuals rises or falls in a step.

**Model.** A population of fixed size $N$ contains $i$ individuals of type A, $j$ of type B and $N-i-j$ of type C, with state space $\Lambda_N=\{(i,j):i,j\ge0,\ i+j\le N\}$. Given a pay-off matrix $M=(m_{kl})_{k,l=1}^3$ with all $m_{kl}>0$ (types A, B, C numbered 1, 2, 3) and a selection intensity $w\in[0,1]$, the frequency-dependent fitnesses of A, B and C at state $(i,j)$ are

$$f_{ij}=1-w+w\,\frac{m_{11}(i-1)+m_{12}\,j+m_{13}(N-i-j)}{N-1},\qquad g_{ij}=1-w+w\,\frac{m_{21}\,i+m_{22}(j-1)+m_{23}(N-i-j)}{N-1},\qquad h_{ij}=1-w+w\,\frac{m_{31}\,i+m_{32}\,j+m_{33}(N-i-j-1)}{N-1}.$$

In each Moran step one individual is chosen to reproduce with probability proportional to its fitness (an A with probability $if_{ij}/S_{ij}$, where $S_{ij}=if_{ij}+jg_{ij}+(N-i-j)h_{ij}$) and its offspring replaces a uniformly chosen individual. Let $p^{XY}_{ij}$ be the probability that an $X$ offspring replaces a $Y$ individual. This is the probability that $X$ is chosen to reproduce times the fraction of $Y$ individuals, for instance $p^{AB}_{ij}=\dfrac{if_{ij}}{S_{ij}}\,\dfrac{j}{N}$. Let

$$Z^+_{ij}=p^{AB}_{ij}+p^{AC}_{ij},\qquad Z^-_{ij}=p^{BA}_{ij}+p^{CA}_{ij}$$

be the probabilities that the number of A individuals goes up or down by one. Let $\alpha_{ij}$ be the probability that A eventually fixes, starting from $(i,j)$.

**Comparison chains.** A birth–death chain on $\{0,\dots,N\}$ is a Markov chain with absorbing states $0$ and $N$. From any other state $i$ it moves only to $i+1$ (a birth, with probability $a_i$) or to $i-1$ (a death, with probability $b_i$), or it stays at $i$. Its fixation probability at $N$ is the probability of absorption at $N$ starting from $i$. Let $j$ range over $\{0,\dots,N-i\}$, and set $a_i^{\rm low}=\min_jZ^+_{ij}$, $b_i^{\rm low}=\max_jZ^-_{ij}$, $a_i^{\rm up}=\max_jZ^+_{ij}$ and $b_i^{\rm up}=\min_jZ^-_{ij}$. Let $\pi_i^{\rm low}$ be the fixation probability at $N$ of the birth–death chain with birth and death probabilities $a_i^{\rm low}$ and $b_i^{\rm low}$. Let $\pi_i^{\rm up}$ be the fixation probability of the chain with $a_i^{\rm up}$ and $b_i^{\rm up}$.

**Theorem.** For all $(i,j)\in\Lambda_N$, one has $\pi_i^{\rm low}\le\alpha_{ij}\le\pi_i^{\rm up}$ for large enough $N$.

## Expansion

A birth–death chain with birth/death ratio $r_i=a_i/b_i$ has the explicit fixation probability $\pi_i=\big(1+\sum_{\ell=1}^{i-1}\prod_{k\le\ell}r_k^{-1}\big)/\big(1+\sum_{\ell=1}^{N-1}\prod_{k\le\ell}r_k^{-1}\big)$, which increases in every $r_k$.

## Depends on

None.

## Proof depends on

- [Coupling lower bound for three-strategy fixation](coupling-lower-bound-for-three-strategy-fixation.md)
- [Coupling upper bound for three-strategy fixation](coupling-upper-bound-for-three-strategy-fixation.md)
- [Common extremizer of A-step probabilities](common-extremizer-of-a-step-probabilities.md)

## Sources

- Eliza M. Ferreira, Armando G. M. Neves, "Fixation probabilities for the Moran process with three or more strategies: general and coupling results", arXiv:1811.09552: Theorem 5. <https://doi.org/10.48550/arXiv.1811.09552> Published version: Journal of Mathematical Biology 81 (2020) 277–314, <https://doi.org/10.1007/s00285-020-01510-0>.
