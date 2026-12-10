# Irreducibility of the three-stage gene process

This page concerns the communication structure of the Markov process of the classical three-stage model of protein production. It asks which states of gene, mRNA number and protein number the process can reach from which, depending on whether the active gene can switch off.

In the classical three-stage model of protein production, a gene switches between an inactive state $I=0$ and an active state $I=1$ at rates $k_+$ ($0\to1$) and $k_-$ ($1\to0$); while active it produces mRNAs at rate $k_M$; each mRNA lives an $\mathrm{Exp}(\gamma_M)$ time and produces proteins at rate $k_P$; each protein lives an $\mathrm{Exp}(\gamma_P)$ time. Here $\mathrm{Exp}(\gamma)$ is the exponential distribution with rate $\gamma$ (mean $1/\gamma$).

For $t \ge 0$, $I(t)\in\{0,1\}$ is the state of the gene, $M(t)\in\mathbb{N}$ the number of mRNAs and $P(t)\in\mathbb{N}$ the number of proteins at time $t$. The process $(I(t), M(t), P(t))$ is a continuous-time Markov process on $\{0,1\}\times\mathbb{N}^2$. Its only jumps from a state $(i,x,y)$ go to $(1,x,y)$ at rate $k_+$ if $i=0$, to $(0,x,y)$ at rate $k_-$ if $i=1$, to $(i,x+1,y)$ at rate $k_M$ if $i=1$, to $(i,x-1,y)$ at rate $\gamma_M x$, to $(i,x,y+1)$ at rate $k_P x$, and to $(i,x,y-1)$ at rate $\gamma_P y$.

The process is irreducible on a set of states if, for any two states $z$ and $z'$ in that set, the process started at $z$ reaches $z'$ with positive probability. A state is transient if the process started at it returns to it with probability less than $1$.

**Lemma.** With $k_+, k_M, \gamma_M, k_P, \gamma_P > 0$ and $k_- \ge 0$, consider the process $(I(t), M(t), P(t))$. It is irreducible on $\{0,1\}\times\mathbb{N}^2$ when $k_- > 0$; when $k_- = 0$ the states with $I = 0$ are transient.

## Sources

- Philippe Robert, "Mathematical models of gene expression", Probability Surveys 16 (2019), 277–332, <https://doi.org/10.1214/19-ps332>; numbering as in arXiv:1905.02578: Section 2, paragraph before Proposition 2.
