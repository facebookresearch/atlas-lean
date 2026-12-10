# McKean–Vlasov limit of a large metapopulation

This page concerns a metapopulation of many small demes, followed on the slow time scale of rare mutation and migration. It asks how the distribution of traits over all demes behaves as the number of demes grows to infinity.

**Setting.** A metapopulation has $K$ demes of $N$ individuals with a heritable trait in $\mathbb{R}^d$. Each deme follows a Moran process with selection; mutation and migration are rare enough that each deme is monomorphic except during brief fixation events. In a deme with label $r\in[0,1]$, an individual of trait $x$ is replaced by a copy of a deme-mate of trait $y$ at rate $c(r,x,y)>0$, mutates at rate $\gamma\theta(r,x)$ to a trait drawn from the mutation kernel $Q(r,x,dy)$, and is replaced by a migrant of trait $y$ from deme $r'$ at rate $\gamma\lambda((r,x),(r',y))/K$; the slow time scale is the rare mutation and migration limit $\gamma\to0$ from initially monomorphic demes. Let $\alpha(r,y,x)$ be the probability that a single individual of trait $y$ fixes in a deme with label $r$ of residents with trait $x$, without mutation or migration. On the slow time scale deme $\ell$ carries one trait $X^{\ell,K}_t$, and the empirical (label, trait) distribution is

$$\nu^K_t=\frac1K\sum_{\ell=1}^K\delta_{(\ell/K,\,X^{\ell,K}_t)},$$

a probability measure on $[0,1]\times\mathbb{R}^d$; $\nu^K_0$ is its value at time $0$. The nonlinear (McKean–Vlasov) equation for a process $(\nu_t)_{t\ge0}$ of probability measures on $[0,1]\times\mathbb{R}^d$ reads, for every bounded continuous function $\psi$ on $[0,1]\times\mathbb{R}^d$,

$$\frac{d}{dt}\iint\psi(r,x)\,\nu_t(dr,dx)=N\iint\theta(r,x)\,\nu_t(dr,dx)\int\alpha(r,y,x)\,Q(r,x,dy)\,[\psi(r,y)-\psi(r,x)]+N^2\iint\nu_t(dr,dx)\iint\nu_t(dr',dy)\,\lambda((r,x),(r',y))\,\alpha(r,y,x)\,[\psi(r,y)-\psi(r,x)].$$

Its first term comes from mutation followed by fixation, and its second from migrants drawn from the current metapopulation distribution followed by fixation.

**Assumptions.**

- *(Assumption 1, bounded rates.)* The maps $c$, $\theta$ and $\lambda$ are non-negative and measurable, and there is $C>0$ with $c(r,x,y)\le C$, $\theta(r,x)\le C$ and $\lambda((r,x),(r',y))\le C$ for all $(r,r',x,y)\in[0,1]^2\times(\mathbb{R}^d)^2$.
- *(Assumption 2, convergent initial data and continuous rates.)* The initial empirical (label, trait) distributions $\nu^K_0$ converge in law to some $\nu_0$ as $K\to\infty$; for each of the finitely many tagged demes, with labels $\ell^K_1,\dots,\ell^K_J$, the scaled label $\ell^K_j/K$ and the initial trait $X^{\ell^K_j,K}_0$ converge to a limit $(r^j,X^j_0)$; and $\theta$, the product $\lambda\alpha$ and the kernel $Q$ are continuous.

**Theorem.** Under Assumptions 1 and 2, as $K\to\infty$, the empirical trait distribution converges in law to the solution of a nonlinear (McKean–Vlasov) equation started from the limit of the initial empirical distributions: the process $\nu^K$ converges in law to the solution $\nu$ of the equation above with initial value $\nu_0$.

## Proof idea

Each deme is a single "particle" whose trait jumps through successful migration or mutation, with rates depending on the global trait distribution; this mean-field interaction gives propagation of chaos as the number of demes grows.

## Sources

- A. Lambert, H. Leman, H. Morlon and J. Tchouanti, "Evolution of a trait distributed over a large fragmented population: propagation of chaos meets adaptive dynamics", Journal of Mathematical Biology 92 (2026), article 70, <https://doi.org/10.1007/s00285-026-02371-9>. Numbering as in the preprint arXiv:2503.13154v1, <https://arxiv.org/abs/2503.13154v1>: Theorem 4.1.
