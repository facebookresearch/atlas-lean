# Common extremizer of A-step probabilities

This page concerns the Moran process with three strategies A, B and C. The number of A individuals is held fixed, and the page compares at which number of B individuals the probabilities of one more A and of one fewer A in a step take their extreme values.

**Model.** A population of fixed size $N$ contains $i$ individuals of type A, $j$ of type B and $N-i-j$ of type C, with state space $\Lambda_N=\{(i,j):i,j\ge0,\ i+j\le N\}$. Given a pay-off matrix $M=(m_{kl})_{k,l=1}^3$ with all $m_{kl}>0$ (types A, B, C numbered 1, 2, 3) and a selection intensity $w\in[0,1]$, the frequency-dependent fitnesses of A, B and C at state $(i,j)$ are

$$f_{ij}=1-w+w\,\frac{m_{11}(i-1)+m_{12}\,j+m_{13}(N-i-j)}{N-1},\qquad g_{ij}=1-w+w\,\frac{m_{21}\,i+m_{22}(j-1)+m_{23}(N-i-j)}{N-1},\qquad h_{ij}=1-w+w\,\frac{m_{31}\,i+m_{32}\,j+m_{33}(N-i-j-1)}{N-1}.$$

In each Moran step one individual is chosen to reproduce with probability proportional to its fitness (an A with probability $if_{ij}/S_{ij}$, where $S_{ij}=if_{ij}+jg_{ij}+(N-i-j)h_{ij}$) and its offspring replaces a uniformly chosen individual. Let $p^{XY}_{ij}$ be the probability that an $X$ offspring replaces a $Y$ individual. This is the probability that $X$ is chosen to reproduce times the fraction of $Y$ individuals, for instance $p^{AB}_{ij}=\dfrac{if_{ij}}{S_{ij}}\,\dfrac{j}{N}$. Let

$$Z^+_{ij}=p^{AB}_{ij}+p^{AC}_{ij},\qquad Z^-_{ij}=p^{BA}_{ij}+p^{CA}_{ij}$$

be the probabilities that the number of A individuals goes up or down by one.

**Proposition.** For each fixed $i$, with $j$ ranging over $\{0,1,\dots,N-i\}$, the extremizing $j$ for $Z^+$ and $Z^-$ coincide. The minimum of $Z^+_{ij}$ and the maximum of $Z^-_{ij}$ are attained at the same $j$, and the maximum of $Z^+_{ij}$ and the minimum of $Z^-_{ij}$ are also attained at the same $j$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Eliza M. Ferreira, Armando G. M. Neves, "Fixation probabilities for the Moran process with three or more strategies: general and coupling results", arXiv:1811.09552: Proposition 2. <https://doi.org/10.48550/arXiv.1811.09552> Published version: Journal of Mathematical Biology 81 (2020) 277–314, <https://doi.org/10.1007/s00285-020-01510-0>.
