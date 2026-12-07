# Coupling upper bound for three-strategy fixation

This page compares the fixation probability of type A in the Moran process with three strategies with the fixation probability of a birth–death chain run on the same randomness. It asks which conditions on the chain's birth and death probabilities make the chain give an upper bound.

**Model.** A population of fixed size $N$ contains $i$ individuals of type A, $j$ of type B and $N-i-j$ of type C, with state space $\Lambda_N=\{(i,j):i,j\ge0,\ i+j\le N\}$. Given a pay-off matrix $M=(m_{kl})_{k,l=1}^3$ with all $m_{kl}>0$ (types A, B, C numbered 1, 2, 3) and a selection intensity $w\in[0,1]$, the frequency-dependent fitnesses of A, B and C at state $(i,j)$ are

$$f_{ij}=1-w+w\,\frac{m_{11}(i-1)+m_{12}\,j+m_{13}(N-i-j)}{N-1},\qquad g_{ij}=1-w+w\,\frac{m_{21}\,i+m_{22}(j-1)+m_{23}(N-i-j)}{N-1},\qquad h_{ij}=1-w+w\,\frac{m_{31}\,i+m_{32}\,j+m_{33}(N-i-j-1)}{N-1}.$$

In each Moran step one individual is chosen to reproduce with probability proportional to its fitness (an A with probability $if_{ij}/S_{ij}$, where $S_{ij}=if_{ij}+jg_{ij}+(N-i-j)h_{ij}$) and its offspring replaces a uniformly chosen individual. Let $p^{XY}_{ij}$ be the probability that an $X$ offspring replaces a $Y$ individual. This is the probability that $X$ is chosen to reproduce times the fraction of $Y$ individuals, for instance $p^{AB}_{ij}=\dfrac{if_{ij}}{S_{ij}}\,\dfrac{j}{N}$. Let

$$Z^+_{ij}=p^{AB}_{ij}+p^{AC}_{ij},\qquad Z^-_{ij}=p^{BA}_{ij}+p^{CA}_{ij}$$

be the probabilities that the number of A individuals goes up or down by one. Let $\alpha_{ij}$ be the probability that A eventually fixes, starting from $(i,j)$.

**Birth–death chain.** A birth–death chain on $\{0,\dots,N\}$ is a Markov chain with absorbing states $0$ and $N$. From any other state $i$ it moves only to $i+1$ (a birth, with probability $a_i>0$) or to $i-1$ (a death, with probability $b_i>0$), or it stays at $i$. We set $a_0=b_N=0$. Its fixation probability $\pi_i$ at $N$ is the probability of absorption at $N$ starting from $i$.

**Theorem.** Let a birth–death chain on $\{0,\dots,N\}$ have birth and death probabilities $a_i,b_i$ and fixation probability $\pi_i$ at $N$. If $a_i\ge Z^+_{ij}$, $b_i\le Z^-_{ij}$ and $b_{i+1}\le1-Z^+_{ij}$ for all $(i,j)$, then $\alpha_{ij}\le\pi_i$.

## Expansion

The comparison chain is built from the same uniform random variables as the Moran chain, so its A-count never falls below the Moran A-count. The extra condition on $b_{i+1}$ prevents the two counts from crossing when they are adjacent.

## Depends on

None.

## Proof depends on

None.

## Sources

- Eliza M. Ferreira, Armando G. M. Neves, "Fixation probabilities for the Moran process with three or more strategies: general and coupling results", arXiv:1811.09552: Theorem 3. <https://doi.org/10.48550/arXiv.1811.09552> Published version: Journal of Mathematical Biology 81 (2020) 277–314, <https://doi.org/10.1007/s00285-020-01510-0>.
