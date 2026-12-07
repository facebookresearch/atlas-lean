# Unique invariant law with finite second moments

This page concerns the equilibrium of the classical three-stage model of protein production. It asks whether the Markov process of gene state, mRNA number and protein number has exactly one invariant law, and whether the mRNA and protein numbers under it have finite second moments.

In the classical three-stage model of protein production, a gene switches between an inactive state $I=0$ and an active state $I=1$ at rates $k_+$ ($0\to1$) and $k_-$ ($1\to0$); while active it produces mRNAs at rate $k_M$; each mRNA lives an $\mathrm{Exp}(\gamma_M)$ time and produces proteins at rate $k_P$; each protein lives an $\mathrm{Exp}(\gamma_P)$ time. Here $\mathrm{Exp}(\gamma)$ is the exponential distribution with rate $\gamma$ (mean $1/\gamma$).

For $t \ge 0$, $I(t)\in\{0,1\}$ is the state of the gene, $M(t)\in\mathbb{N}$ the number of mRNAs and $P(t)\in\mathbb{N}$ the number of proteins at time $t$. The process $(I(t), M(t), P(t))$ is a continuous-time Markov process on $\{0,1\}\times\mathbb{N}^2$. Its only jumps from a state $(i,x,y)$ go to $(1,x,y)$ at rate $k_+$ if $i=0$, to $(0,x,y)$ at rate $k_-$ if $i=1$, to $(i,x+1,y)$ at rate $k_M$ if $i=1$, to $(i,x-1,y)$ at rate $\gamma_M x$, to $(i,x,y+1)$ at rate $k_P x$, and to $(i,x,y-1)$ at rate $\gamma_P y$.

An invariant law is a probability distribution $\pi$ on $\{0,1\}\times\mathbb{N}^2$ such that the process started with law $\pi$ has law $\pi$ at every time $t \ge 0$.

**Theorem.** With $k_+, k_M, \gamma_M, k_P, \gamma_P > 0$ and $k_- \ge 0$, the process $(I(t), M(t), P(t))$ has a unique invariant law, which has finite second moments: if $\pi$ is this law, then $\sum_{(i,x,y)\in\{0,1\}\times\mathbb{N}^2} (x^2+y^2)\,\pi(i,x,y) < +\infty$.

## Sources

- Philippe Robert, "Mathematical models of gene expression", Probability Surveys 16 (2019), 277–332, <https://doi.org/10.1214/19-ps332>; numbering as in arXiv:1905.02578: Section 2, Proposition 2.
