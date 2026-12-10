# Propagation of chaos for homogeneous demes

This page concerns a large metapopulation of small demes whose rates are the same in every deme and whose initial deme traits are drawn independently. It asks how the traits of a few fixed demes behave jointly as the number of demes grows.

**Setting.** A metapopulation has $K$ demes of $N$ individuals with a heritable trait in $\mathbb{R}^d$. Each deme follows a Moran process with selection; mutation and migration are rare enough that each deme is monomorphic except during brief fixation events. In a deme with label $r\in[0,1]$, an individual of trait $x$ is replaced by a copy of a deme-mate of trait $y$ at rate $c(r,x,y)>0$, mutates at rate $\gamma\theta(r,x)$ to a trait drawn from the mutation kernel $Q(r,x,dy)$, and is replaced by a migrant of trait $y$ from deme $r'$ at rate $\gamma\lambda((r,x),(r',y))/K$; the slow time scale is the rare mutation and migration limit $\gamma\to0$ from initially monomorphic demes. Let $\alpha(r,y,x)$ be the probability that a single individual of trait $y$ fixes in a deme with label $r$ of residents with trait $x$, without mutation or migration. On the slow time scale deme $\ell$ carries one trait $X^{\ell,K}_t$, and the empirical (label, trait) distribution is $\nu^K_t=\frac1K\sum_{\ell=1}^K\delta_{(\ell/K,\,X^{\ell,K}_t)}$, with value $\nu^K_0$ at time $0$. The tagged demes are finitely many demes with labels $\ell^K_1,\dots,\ell^K_J$, whose traits are $X^{\ell^K_1,K}_t,\dots,X^{\ell^K_J,K}_t$.

The metapopulation is homogeneous when none of $c$, $\theta$, $Q$ and $\lambda$ depends on deme labels; one then writes $\theta(x)$, $Q(x,dy)$, $\lambda(x,y)$ and $\alpha(y,x)$. The initial traits are i.i.d. when $X^{1,K}_0,\dots,X^{K,K}_0$ are independent with a common law $\mu_0$ on $\mathbb{R}^d$. The time-inhomogeneous pure-jump Markov process $X$ driven by the limiting distribution starts with law $\mu_0$, has law $\mu_t$ at time $t$ (the limiting metapopulation trait distribution), and switches from trait $x$ to trait $y$ at rate

$$N\theta(x)\,\alpha(y,x)\,Q(x,dy)\;+\;N^2\lambda(x,y)\,\alpha(y,x)\,\mu_{t-}(dy),$$

the first term from mutation (rate $\theta$, kernel $Q$) and the second from migrants drawn from the current metapopulation trait distribution with migration rate $\lambda$; here $\mu_{t-}$ is the law just before time $t$.

**Assumptions.**

- *(Assumption 1, bounded rates.)* The maps $c$, $\theta$ and $\lambda$ are non-negative and measurable, and there is $C>0$ with $c(r,x,y)\le C$, $\theta(r,x)\le C$ and $\lambda((r,x),(r',y))\le C$ for all $(r,r',x,y)\in[0,1]^2\times(\mathbb{R}^d)^2$.
- *(Assumption 2, convergent initial data and continuous rates.)* The initial empirical (label, trait) distributions $\nu^K_0$ converge in law to some $\nu_0$ as $K\to\infty$; for each of the finitely many tagged demes, the scaled label $\ell^K_j/K$ and the initial trait $X^{\ell^K_j,K}_0$ converge to a limit $(r^j,X^j_0)$; and $\theta$, the product $\lambda\alpha$ and the kernel $Q$ are continuous.

**Theorem.** Under Assumptions 1 and 2, as $K\to\infty$, in a homogeneous metapopulation with i.i.d. initial traits, finitely many tagged demes become independent copies of a time-inhomogeneous pure-jump Markov process driven by the limiting distribution: the traits $(X^{\ell^K_1,K},\dots,X^{\ell^K_J,K})$ of the tagged demes converge in law to $J$ independent copies of the process $X$ above.

## Proof idea

Each deme is a single "particle" whose trait jumps through successful migration or mutation, with rates depending on the global trait distribution; this mean-field interaction gives propagation of chaos as the number of demes grows.

## Sources

- A. Lambert, H. Leman, H. Morlon and J. Tchouanti, "Evolution of a trait distributed over a large fragmented population: propagation of chaos meets adaptive dynamics", Journal of Mathematical Biology 92 (2026), article 70, <https://doi.org/10.1007/s00285-026-02371-9>. Numbering as in the preprint arXiv:2503.13154v1, <https://arxiv.org/abs/2503.13154v1>: Corollary 4.2.
