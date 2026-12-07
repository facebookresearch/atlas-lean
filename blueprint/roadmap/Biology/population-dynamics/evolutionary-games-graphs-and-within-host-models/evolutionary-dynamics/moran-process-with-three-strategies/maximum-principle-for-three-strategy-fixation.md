# Maximum principle for three-strategy fixation

This page concerns the fixation probabilities of the Moran process with three strategies A, B and C. It views them as functions on the triangular mesh of population states and asks where, on a connected set of states, these functions take their largest and smallest values.

**Model.** A population of fixed size $N$ contains $i$ individuals of type A, $j$ of type B and $N-i-j$ of type C, with state space $\Lambda_N=\{(i,j):i,j\ge0,\ i+j\le N\}$. Given a pay-off matrix $M=(m_{kl})_{k,l=1}^3$ with all $m_{kl}>0$ (types A, B, C numbered 1, 2, 3) and a selection intensity $w\in[0,1]$, the frequency-dependent fitnesses of A, B and C at state $(i,j)$ are

$$f_{ij}=1-w+w\,\frac{m_{11}(i-1)+m_{12}\,j+m_{13}(N-i-j)}{N-1},\qquad g_{ij}=1-w+w\,\frac{m_{21}\,i+m_{22}(j-1)+m_{23}(N-i-j)}{N-1},\qquad h_{ij}=1-w+w\,\frac{m_{31}\,i+m_{32}\,j+m_{33}(N-i-j-1)}{N-1}.$$

In each Moran step one individual is chosen to reproduce with probability proportional to its fitness (an A with probability $if_{ij}/S_{ij}$, where $S_{ij}=if_{ij}+jg_{ij}+(N-i-j)h_{ij}$) and its offspring replaces a uniformly chosen individual. Let $\alpha_{ij}$ be the probability that A eventually fixes, starting from $(i,j)$, and let $\beta_{ij}$ and $\gamma_{ij}$ be the fixation probabilities of B and C from the same state.

Two states are neighbours when they differ by one of $(\pm1,\mp1)$, $(\pm1,0)$ or $(0,\pm1)$, that is, when one Moran step can move between them. Each state has at most six neighbours. A region $R\subset\Lambda_N$ is connected when any two of its states are joined by a chain of neighbouring states in $R$. Its boundary consists of the states of $R$ whose six neighbours do not all lie in $R$.

**Proposition.** For the fixation probability $\alpha$ of A, maxima and minima of $\alpha$ on any connected region are attained on its boundary. The same holds for the fixation probabilities $\beta,\gamma$ of B and C.

## Depends on

None.

## Proof depends on

None.

## Sources

- Eliza M. Ferreira, Armando G. M. Neves, "Fixation probabilities for the Moran process with three or more strategies: general and coupling results", arXiv:1811.09552: Proposition 1. <https://doi.org/10.48550/arXiv.1811.09552> Published version: Journal of Mathematical Biology 81 (2020) 277–314, <https://doi.org/10.1007/s00285-020-01510-0>.
