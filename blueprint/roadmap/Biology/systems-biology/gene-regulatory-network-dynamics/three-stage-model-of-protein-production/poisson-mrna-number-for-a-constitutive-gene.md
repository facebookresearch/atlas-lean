# Poisson mRNA number for a constitutive gene

This page concerns the classical three-stage model of protein production when the gene never switches off. It answers what the law of the number of mRNAs is at equilibrium.

In the classical three-stage model of protein production, a gene switches between an inactive state $I=0$ and an active state $I=1$ at rates $k_+$ ($0\to1$) and $k_-$ ($1\to0$); while active it produces mRNAs at rate $k_M$; each mRNA lives an $\mathrm{Exp}(\gamma_M)$ time and produces proteins at rate $k_P$; each protein lives an $\mathrm{Exp}(\gamma_P)$ time. Here $\mathrm{Exp}(\gamma)$ is the exponential distribution with rate $\gamma$ (mean $1/\gamma$). The gene is constitutively active when $k_- = 0$, so that once active it never becomes inactive.

For $t \ge 0$, $I(t)\in\{0,1\}$ is the state of the gene, $M(t)\in\mathbb{N}$ the number of mRNAs and $P(t)\in\mathbb{N}$ the number of proteins at time $t$. The process $(I(t), M(t), P(t))$ is a continuous-time Markov process on $\{0,1\}\times\mathbb{N}^2$. Its only jumps from a state $(i,x,y)$ go to $(1,x,y)$ at rate $k_+$ if $i=0$, to $(0,x,y)$ at rate $k_-$ if $i=1$, to $(i,x+1,y)$ at rate $k_M$ if $i=1$, to $(i,x-1,y)$ at rate $\gamma_M x$, to $(i,x,y+1)$ at rate $k_P x$, and to $(i,x,y-1)$ at rate $\gamma_P y$.

An invariant law is a probability distribution $\pi$ on $\{0,1\}\times\mathbb{N}^2$ such that the process started with law $\pi$ has law $\pi$ at every time $t \ge 0$. A random variable $X$ with values in $\mathbb{N}$ has a Poisson distribution if, for some $\lambda > 0$, $\mathbb{P}(X = n) = e^{-\lambda}\lambda^n/n!$ for every $n \in \mathbb{N}$.

**Theorem.** Let $k_+, k_M, \gamma_M, k_P, \gamma_P > 0$. Then, for a constitutively active gene ($k_- = 0$) the mRNA number is Poisson: if $(I,M,P)$ has the invariant law of $(I(t), M(t), P(t))$, then $M$ has a Poisson distribution.

## Sources

- Philippe Robert, "Mathematical models of gene expression", Probability Surveys 16 (2019), 277–332, <https://doi.org/10.1214/19-ps332>; numbering as in arXiv:1905.02578: Section 4, Proposition "Equilibrium of the state of mRNAs" (label theoMemp), part 1.
