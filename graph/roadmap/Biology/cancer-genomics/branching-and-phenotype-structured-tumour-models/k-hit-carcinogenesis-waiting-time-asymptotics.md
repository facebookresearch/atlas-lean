# Waiting-time asymptotics for k-hit carcinogenesis in spatial tissues

In the spatial mutation-accumulation model of Foo, Leder and Schweinsberg, the asymptotic law of the waiting time until some site carries $k$ mutations is known essentially completely when $k=2$ or when all mutation rates are equal. It is open what the asymptotic law is for $k\ge 3$ with general mutation rates, in every parameter regime.

**Model.** Let $d\ge 1$, $L>0$, $N=L^d$, and let $\mathbb{T}=[0,L]^d$ be the $d$-dimensional torus with its Euclidean distance. Initially no site carries a mutation. For $i\in\{1,\dots,k\}$, at the points of a Poisson process of rate $\mu_i>0$ per unit area and unit time, a site that carries exactly $i-1$ mutations acquires an $i$-th mutation; every mutation then spreads at speed $\alpha>0$, so that $t$ time units after it appears, the region carrying it (together with the earlier mutations of its originating site) is the ball of radius $\alpha t$ around its origin. Let

$$\sigma_k=\inf\{t\ge 0:\ \text{some site carries }k\text{ mutations at time }t\}.$$

The asymptotics take $N\to\infty$ with $\alpha=\alpha(N)$ and $\mu_i=\mu_i(N)$ varying with $N$.

**Question.** For $k\ge 3$ and general rates $\mu_1,\dots,\mu_k$, in each regime of their asymptotic relations to $N$ and $\alpha$, find normalizing constants $c_N>0$ and a nondegenerate law $\mathcal{L}$ with $c_N\sigma_k\Rightarrow\mathcal{L}$, and identify the law in the regime where the arrival times of all mutation types are of the same order.

## What would settle it

A theorem covering all regimes of $(\mu_1,\dots,\mu_k,\alpha,N)$ for every $k\ge 3$ (up to boundary cases between regimes) with $c_N$ and $\mathcal{L}$ explicit, including a description of the limit law in the regime where Foo, Leder and Schweinsberg obtain only a nondegenerate limit.

## Status

Status (as of 2026-12-12): Open problem as posed by Foo, Leder and Schweinsberg (2020, Section 1 and Section 3). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

Foo, Leder and Schweinsberg compute the asymptotic distribution of $\sigma_k$ for some ranges of parameters and write that for $k\ge 3$, "because of the complexity of the problem, while we state some of our results for general mutation rates $\mu_i$, our results are only essentially complete in the case when we assume all mutation rates are the same" (Section 1). In the regime where all arrival times are of the same order they prove $N\mu\sigma_k\Rightarrow X$ for a nondegenerate $X$ and state: "We are unable to describe completely the distribution of $X$" (Section 3). Their work builds on Durrett, Foo and Leder for $k=2$. For related models, Armitage and Doll introduced the multistage theory, Iwasa, Michor and Nowak described stochastic tunnels, Schweinsberg treated the well-mixed waiting time for $m$ mutations, and Durrett and Moseley treated two neutral mutations in a lattice Moran model in dimensions $d\ge 2$.

## Depends on

None.

## Proof depends on

None.

## Expansion

A formal statement defines the Poisson mutation processes on the torus, the deterministic spread at speed $\alpha$, the resulting mutation regions and the hitting time $\sigma_k$. For each $k\ge 3$ and each regime given by asymptotic relations among $N$, $\alpha$ and the $\mu_i$, the target is a proposition `Tendsto (fun N => law (c N * σ k N)) atTop (𝓝 L)` with explicit `c` and `L`.

## Sources

- J. Foo, K. Leder and J. Schweinsberg, *Mutation timing in a spatial model of evolution*, Stochastic Processes and their Applications 130 (2020), 6388–6413; Sections 1 and 3 in arXiv:2001.01175v1. <https://doi.org/10.1016/j.spa.2020.05.015>
- R. Durrett, J. Foo and K. Leder, *Spatial Moran models, II: cancer initiation in spatially structured tissue*, Journal of Mathematical Biology 72 (2016), 1369–1400. <https://doi.org/10.1007/s00285-015-0912-1>
- R. Durrett and S. Moseley, *Spatial Moran models I. Stochastic tunneling in the neutral case*, The Annals of Applied Probability 25 (2015), 104–115. <https://doi.org/10.1214/13-AAP989>
- J. Schweinsberg, *Waiting for m mutations*, Electronic Journal of Probability 13 (2008), 1442–1478. <https://doi.org/10.1214/EJP.v13-540>
- Y. Iwasa, F. Michor and M. A. Nowak, *Stochastic tunnels in evolutionary dynamics*, Genetics 166 (2004), 1571–1579. <https://doi.org/10.1534/genetics.166.3.1571>
- P. Armitage and R. Doll, *The age distribution of cancer and a multi-stage theory of carcinogenesis*, British Journal of Cancer 8 (1954), 1–12. <https://doi.org/10.1038/bjc.1954.1>
