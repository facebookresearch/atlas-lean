# Strict Nash equilibria and fixation in large three-strategy Moran populations

**Setting.** Fix a pay-off matrix $M=(m_{kl})_{k,l=1}^3$ with all $m_{kl}>0$ (types A, B, C numbered 1, 2, 3) and a selection intensity $w\in(0,1]$ (the source allows $w\in[0,1]$; at $w=0$ all fitnesses equal $1$ and none of the hypotheses below can hold). For each $N$, the size-$N$ process is the three-strategy Moran process with $i$ individuals of type A, $j$ of type B and $N-i-j$ of type C, in which an individual is chosen to reproduce with probability proportional to its fitness and its offspring replaces a uniformly chosen individual; the fitnesses are the source's (16), $f_{ij}=1-w+w\frac{m_{11}(i-1)+m_{12}j+m_{13}(N-i-j)}{N-1}$, $g_{ij}=1-w+w\frac{m_{21}i+m_{22}(j-1)+m_{23}(N-i-j)}{N-1}$ and $h_{ij}=1-w+w\frac{m_{31}i+m_{32}j+m_{33}(N-i-j-1)}{N-1}$. The deterministic fitnesses (the source's (21)) are $F(x,y)=1-w+w[m_{11}x+m_{12}y+m_{13}(1-x-y)]$, $G(x,y)=1-w+w[m_{21}x+m_{22}y+m_{23}(1-x-y)]$ and $H(x,y)=1-w+w[m_{31}x+m_{32}y+m_{33}(1-x-y)]$, so that $f_{ij}=F(i/N,j/N)+O(1/N)$ and likewise for $g$ and $h$. At frequencies $x=i/N$ of A and $y=j/N$ of B, let $Z^\pm_{ij}$ be the one-step probabilities of increasing/decreasing the number of A individuals, $A_N(x,y)=\alpha_{\lfloor Nx\rfloor\lfloor Ny\rfloor}$ the fixation probability of A, and $A_{N\setminus x^*}(x,y)$ the probability that A fixes without the A-frequency ever dropping to $x^*$. Let $\Lambda=\{(x,y):x,y\ge0,\ x+y\le1\}$.

**Theorem (drift towards A).** If there are $s>1$, $N^*$ and $x^*\in[0,1)$ such that $Z^+_{ij}/Z^-_{ij}\ge s$ for all $N\ge N^*$, $i/N>x^*$ and all $j$, then $\lim_{N\to\infty}A_N(x,y)=1$ for every $(x,y)\in\Lambda$ with $x>x^*$.

**Theorem (strict Nash equilibrium).** If A is a strict Nash equilibrium, $m_{11}>m_{21}$ and $m_{11}>m_{31}$ (so that, since $w>0$, $F(1,0)>G(1,0)$ and $F(1,0)>H(1,0)$), then there is $x^*\in[0,1)$ with $\lim_{N\to\infty}A_N(x,y)=1$ for all $(x,y)\in\Lambda$ with $x>x^*$.

**Theorem (repelling A).** If there are $s\in(0,1)$, $N^*$ and $x^*\in[0,1)$ with $Z^+_{ij}/Z^-_{ij}\le s$ for all $N\ge N^*$, $i/N>x^*$ and all $j$, then $\lim_{N\to\infty}A_{N\setminus x^*}(x,y)=0$ for all $(x,y)\in\Lambda$ with $x>x^*$. If $F(1,0)<G(1,0)$ and $F(1,0)<H(1,0)$, then there exists $x^*\in[0,1)$ such that $\lim_{N\to\infty}A_{N\setminus x^*}(x,y)=0$ for all $(x,y)\in\Lambda$ with $x>x^*$; this cannot hold for every $x^*$, since for $x^*=0$ the event is plain fixation of A, and the source's example with pay-off rows $(a,b,b),(c,d,d),(c,d,d)$, $a<c$, $d<b$ and $d$ close to $0$ has $A_N(x,y)\to1$ for all $x>0$. If there is $x^*\in(0,1]$ with $F<G$ and $F<H$ on $\{(x,y)\in\Lambda:x<x^*\}$, then $\lim_{N\to\infty}A_N(x,y)=0$ for all $(x,y)\in\Lambda$ with $x<x^*$.

## Proof depends on

- [Maximum principle for three-strategy fixation](maximum-principle-for-three-strategy-fixation.md)
- [Uniqueness of three-strategy Moran fixation](uniqueness-of-three-strategy-moran-fixation.md)
- [Coupling lower bound for three-strategy fixation](coupling-lower-bound-for-three-strategy-fixation.md)
- [Coupling upper bound for three-strategy fixation](coupling-upper-bound-for-three-strategy-fixation.md)
- [Common extremizer of A-step probabilities](common-extremizer-of-a-step-probabilities.md)
- [Extremal comparison chain fixation bounds](extremal-comparison-chain-fixation-bounds.md)
- [Constant-fitness three-strategy fixation bounds](constant-fitness-three-strategy-fixation-bounds.md)
- [Fittest of three constant-fitness types fixes](fittest-of-three-constant-fitness-types-fixes.md)

## Expansion

All statements reduce to one-dimensional birth–death chains by coupling: a lower comparison chain with birth/death ratio at least $s>1$ above $Nx^*$ is a random walk with drift towards $N$ there, so started at $Nx>Nx^*$ it reaches $N$ before $Nx^*$ with probability $1-O(s^{-N(x-x^*)})$. Near $x=1$ the ratio $Z^+_{ij}/Z^-_{ij}=f_{ij}(N-i)/\big(jg_{ij}+(N-i-j)h_{ij}\big)$ is a weighted average of $f_{ij}/g_{ij}$ and $f_{ij}/h_{ij}$, hence at least approximately $F(1,0)/\max(G(1,0),H(1,0))$, which exceeds $1$ for a strict Nash equilibrium, giving the drift region. Applied to the iterated prisoner's dilemma with the three reactive strategies always-defect, almost tit-for-tat and generous tit-for-tat, these bounds show cooperators fix with probability close to $1$ from a large region of initial frequencies once $N$ is large.

## Sources

- Eliza M. Ferreira, Armando G. M. Neves, "Fixation probabilities for the Moran process with three or more strategies: general and coupling results", arXiv:1811.09552: Theorems 6–7 (drift and strict Nash equilibria), Theorems 8–10 (repelling vertex, extinction), Theorems 11–12 and Proposition 5 (birth–death limits), Section 5 (cooperation with three strategies). <https://doi.org/10.48550/arXiv.1811.09552> Published version: Journal of Mathematical Biology 81 (2020) 277–314, <https://doi.org/10.1007/s00285-020-01510-0>.
