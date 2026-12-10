# Invasion by a pairwise dominant trait

This page concerns a large homogeneous metapopulation, without mutation, that starts with finitely many traits. It asks when a single trait ends up carried by the whole metapopulation in the long run.

**Setting.** A metapopulation has a very large number of demes of $N$ individuals with a heritable trait in $\mathbb{R}^d$, the demes being labelled by $r\in[0,1]$ in the limit of infinitely many demes. Each deme follows a Moran process with selection; mutation and migration are rare enough that each deme is monomorphic except during brief fixation events. The metapopulation is homogeneous: its rates do not depend on deme labels, so a resident of trait $x$ meets migrants of trait $y$ at migration rate $\lambda(x,y)$, and $\alpha(y,x)$ is the probability that a single individual of trait $y$ fixes in a deme of residents with trait $x$. The state at time $t$ is a probability measure $\nu_t$ on $[0,1]\times\mathbb{R}^d$, the distribution of (deme label, deme trait), solving the limit equation without mutation: for every bounded continuous function $\psi$ on $[0,1]\times\mathbb{R}^d$,

$$\frac{d}{dt}\iint\psi(r,x)\,\nu_t(dr,dx)=N^2\iint\nu_t(dr,dx)\iint\nu_t(dr',dy)\,\lambda(x,y)\,\alpha(y,x)\,[\psi(r,y)-\psi(r,x)].$$

The metapopulation initially carries finitely many distinct traits $x^1,\dots,x^n$: $\nu_0(dr,dx)=\sum_{i=1}^n w^i_0(r)\,\delta_{x^i}(dx)\,dr$ with $w^i_0\ge0$ and $\sum_{i=1}^n\int_0^1 w^i_0(r)\,dr=1$. For each index $j\in\{1,\dots,n\}$, the mean weight of trait $x^j$ at time $t$ is $\bar w^j_t=\nu_t([0,1]\times\{x^j\})$, the fraction of demes carrying $x^j$. For a fixed index $i^\star\in\{1,\dots,n\}$, $\bar w^{i^\star}_t$ is the mean weight of trait $x^{i^\star}$ at time $t$ and $\bar w^{i^\star}_0$ its value at time $0$. The fitness of trait $y$ against trait $x$ is

$$G(y,x)=N^2\big(\lambda(x,y)\,\alpha(y,x)-\lambda(y,x)\,\alpha(x,y)\big),$$

the payoff matrix has entries $a_{ij}=G(x^i,x^j)$ for $i,j=1,\dots,n$, and in particular $a_{i^\star j}=G(x^{i^\star},x^j)=N^2\big(\lambda(x^j,x^{i^\star})\,\alpha(x^{i^\star},x^j)-\lambda(x^{i^\star},x^j)\,\alpha(x^j,x^{i^\star})\big)$.

**Theorem.** For the limit equation without mutation in a homogeneous metapopulation initially carrying the traits $x^1,\dots,x^n$, let $i^\star\in\{1,\dots,n\}$. If $\bar w^{i^\star}_0>0$ and $a_{i^\star j}>0$ for all $j\ne i^\star$, then $\bar w^{i^\star}_t\to1$: trait $x^{i^\star}$ takes over the metapopulation.

## Proof idea

A trait beating every other trait pairwise increases its weight until fixation.

## Sources

- A. Lambert, H. Leman, H. Morlon and J. Tchouanti, "Evolution of a trait distributed over a large fragmented population: propagation of chaos meets adaptive dynamics", Journal of Mathematical Biology 92 (2026), article 70, <https://doi.org/10.1007/s00285-026-02371-9>. Numbering as in the preprint arXiv:2503.13154v1, <https://arxiv.org/abs/2503.13154v1>: Corollary 5.2.
