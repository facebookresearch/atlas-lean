# Uniqueness of three-strategy Moran fixation

The fixation probabilities of the Moran process with three strategies A, B and C are found by solving a linear system of first-step equations with boundary values. This page asks whether that system determines them unambiguously.

**Model.** A population of fixed size $N$ contains $i$ individuals of type A, $j$ of type B and $N-i-j$ of type C, with state space $\Lambda_N=\{(i,j):i,j\ge0,\ i+j\le N\}$. Given a pay-off matrix $M=(m_{kl})_{k,l=1}^3$ with all $m_{kl}>0$ (types A, B, C numbered 1, 2, 3) and a selection intensity $w\in[0,1]$, the frequency-dependent fitnesses of A, B and C at state $(i,j)$ are

$$f_{ij}=1-w+w\,\frac{m_{11}(i-1)+m_{12}\,j+m_{13}(N-i-j)}{N-1},\qquad g_{ij}=1-w+w\,\frac{m_{21}\,i+m_{22}(j-1)+m_{23}(N-i-j)}{N-1},\qquad h_{ij}=1-w+w\,\frac{m_{31}\,i+m_{32}\,j+m_{33}(N-i-j-1)}{N-1}.$$

In each Moran step one individual is chosen to reproduce with probability proportional to its fitness (an A with probability $if_{ij}/S_{ij}$, where $S_{ij}=if_{ij}+jg_{ij}+(N-i-j)h_{ij}$) and its offspring replaces a uniformly chosen individual. Let $p^{XY}_{ij}$ be the probability that an $X$ offspring replaces a $Y$ individual. This is the probability that $X$ is chosen to reproduce times the fraction of $Y$ individuals, for instance $p^{AB}_{ij}=\dfrac{if_{ij}}{S_{ij}}\,\dfrac{j}{N}$ and $p^{CA}_{ij}=\dfrac{(N-i-j)h_{ij}}{S_{ij}}\,\dfrac{i}{N}$. Let $p^{\rm const}_{ij}$ be the probability that the state does not change. Let $\alpha_{ij}$ be the probability that A eventually fixes, starting from $(i,j)$.

**First-step equations and boundary values.** At each state with $i,j\ge1$ and $i+j\le N-1$,

$$\alpha_{ij}=\frac{p^{AB}_{ij}\alpha_{i+1,j-1}+p^{BA}_{ij}\alpha_{i-1,j+1}+p^{AC}_{ij}\alpha_{i+1,j}+p^{CA}_{ij}\alpha_{i-1,j}+p^{BC}_{ij}\alpha_{i,j+1}+p^{CB}_{ij}\alpha_{i,j-1}}{1-p^{\rm const}_{ij}}.$$

On the boundary, $\alpha_{0,j}=0$. On the edge $i+j=N$ (no C), $\alpha$ is the two-strategy Moran fixation probability

$$\alpha_{i,N-i}=\frac{1+\sum_{\ell=1}^{i-1}\prod_{k=1}^{\ell}(r^{AB}_k)^{-1}}{1+\sum_{\ell=1}^{N-1}\prod_{k=1}^{\ell}(r^{AB}_k)^{-1}},\qquad r^{AB}_k=\frac{f_{k,N-k}}{g_{k,N-k}}.$$

On the edge $j=0$ (no B), $\alpha_{i,0}$ is given by the same formula with $r^{AC}_k=f_{k,0}/h_{k,0}$ in place of $r^{AB}_k$. In particular, $\alpha_{N,0}=1$. The fixation probabilities $\beta_{ij}$ and $\gamma_{ij}$ of B and C satisfy the same first-step equations, with the analogous boundary values.

**Theorem.** The linear system for $\alpha$ (first-step equations on $\Lambda_N$ with boundary values $\alpha=1$ at all-A and $\alpha=0$ wherever $i=0$, the two-type edges $i+j=N$ and $j=0$ reducing to two-strategy Moran processes) has a unique solution. The same holds for the fixation probabilities $\beta,\gamma$ of B and C.

## Depends on

- [Fixation probability of the Moran process](../../../../population-genetics/moran-model/eq-moran-fixation.md)

## Proof depends on

- [Maximum principle for three-strategy fixation](maximum-principle-for-three-strategy-fixation.md)

## Sources

- Eliza M. Ferreira, Armando G. M. Neves, "Fixation probabilities for the Moran process with three or more strategies: general and coupling results", arXiv:1811.09552: Theorem 1. <https://doi.org/10.48550/arXiv.1811.09552> Published version: Journal of Mathematical Biology 81 (2020) 277–314, <https://doi.org/10.1007/s00285-020-01510-0>.
