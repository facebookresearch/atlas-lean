# Means and Fano factors in the three-stage model

This page concerns the equilibrium of the classical three-stage model of protein production. It gives the means of the gene state, the mRNA number and the protein number under the invariant law, and the Fano factors (variance over mean) of the mRNA and protein numbers.

In the classical three-stage model of protein production, a gene switches between an inactive state $I=0$ and an active state $I=1$ at rates $k_+$ ($0\to1$) and $k_-$ ($1\to0$); while active it produces mRNAs at rate $k_M$; each mRNA lives an $\mathrm{Exp}(\gamma_M)$ time and produces proteins at rate $k_P$; each protein lives an $\mathrm{Exp}(\gamma_P)$ time. Here $\mathrm{Exp}(\gamma)$ is the exponential distribution with rate $\gamma$ (mean $1/\gamma$).

For $t \ge 0$, $I(t)\in\{0,1\}$ is the state of the gene, $M(t)\in\mathbb{N}$ the number of mRNAs and $P(t)\in\mathbb{N}$ the number of proteins at time $t$. The process $(I(t), M(t), P(t))$ is a continuous-time Markov process on $\{0,1\}\times\mathbb{N}^2$. Its only jumps from a state $(i,x,y)$ go to $(1,x,y)$ at rate $k_+$ if $i=0$, to $(0,x,y)$ at rate $k_-$ if $i=1$, to $(i,x+1,y)$ at rate $k_M$ if $i=1$, to $(i,x-1,y)$ at rate $\gamma_M x$, to $(i,x,y+1)$ at rate $k_P x$, and to $(i,x,y-1)$ at rate $\gamma_P y$. Writing $q(z,z')$ for the jump rate from $z$ to $z'$, its generator $Q$ acts on a function $f$ on $\{0,1\}\times\mathbb{N}^2$ by $Qf(z) = \sum_{z' \ne z} q(z,z')\,(f(z') - f(z))$.

An invariant law is a probability distribution $\pi$ on $\{0,1\}\times\mathbb{N}^2$ such that the process started with law $\pi$ has law $\pi$ at every time $t \ge 0$. $\mathbb{E}$ denotes expectation and $\mathrm{Var}$ variance. The Fano factor of a random variable $X$ with $\mathbb{E}(X) > 0$ is $\mathrm{Var}(X)/\mathbb{E}(X)$.

**Theorem.** Let $k_+, k_M, \gamma_M, k_P, \gamma_P > 0$ and $k_- \ge 0$. If $(I,M,P)$ has the invariant law of $(I(t), M(t), P(t))$, $\delta_+ = k_+/(k_+ + k_-)$ and $\Lambda = k_+ + k_-$, then

$$\mathbb{E}(I) = \delta_+, \qquad \mathbb{E}(M) = \delta_+ \frac{k_M}{\gamma_M}, \qquad \mathbb{E}(P) = \delta_+ \frac{k_M k_P}{\gamma_M \gamma_P},$$

$$\frac{\mathrm{Var}(M)}{\mathbb{E}(M)} = 1 + (1-\delta_+)\frac{k_M}{\Lambda + \gamma_M},$$

$$\frac{\mathrm{Var}(P)}{\mathbb{E}(P)} = 1 + \frac{k_P}{\gamma_M + \gamma_P} + (1-\delta_+)\frac{k_M k_P}{\gamma_M + \gamma_P}\cdot\frac{\Lambda + \gamma_M + \gamma_P}{(\Lambda + \gamma_M)(\Lambda + \gamma_P)} .$$

In particular the protein Fano factor always exceeds $1$.

## Expansion

At equilibrium $\mathbb{E}[Q f(I,M,P)] = 0$ for the generator $Q$ and polynomial test functions $f(i,x,y)$. The choices $f = i, x, y$ give the three means; $f = x^2, y^2, xy, ix, iy$ give a closed linear system for $\mathbb{E}(M^2), \mathbb{E}(P^2), \mathbb{E}(MP), \mathbb{E}(IM), \mathbb{E}(IP)$, whose solution yields the variances. The excess over $1$ splits into a translational-burst term $k_P/(\gamma_M+\gamma_P)$ and a promoter-switching term proportional to $1-\delta_+$.

## Sources

- Philippe Robert, "Mathematical models of gene expression", Probability Surveys 16 (2019), 277–332, <https://doi.org/10.1214/19-ps332>; numbering as in arXiv:1905.02578: Section 2, the proposition on the means and Fano factors of $M$ and $P$ (label PaulProp).
