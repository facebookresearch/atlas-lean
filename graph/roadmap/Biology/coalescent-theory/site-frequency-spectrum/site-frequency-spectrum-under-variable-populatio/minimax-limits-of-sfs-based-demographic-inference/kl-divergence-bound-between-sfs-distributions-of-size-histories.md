# KL divergence bound between SFS distributions of size histories

**Setting.** Under Kingman's coalescent with deterministic population size $\eta:[0,\infty)\to(0,\infty)$ (pairwise coalescence rate $1/\eta(t)$ at time $t$ in the past) and infinite-sites mutation with known ancestral allele, assume that $1/\eta$ is integrable on every interval $[0,t]$ and, with $R_\eta(t)=\int_0^t\eta(u)^{-1}du$, that $\int_0^\infty e^{-R_\eta(t)}\,dt<\infty$. For a sample of size $n\ge2$ and $1\le b\le n-1$, let $L_{n,b}(\eta)$ be the expected total length of the branches of the sample's genealogy that subtend exactly $b$ leaves, and $L_n(\eta)=\sum_bL_{n,b}(\eta)$ the expected total tree length; the probability that a segregating site carries $b$ derived alleles is $q^{(\eta)}_{n,b}=L_{n,b}(\eta)/L_n(\eta)$. With $a_m=\binom m2$, the expected time to the first coalescence among $m$ lineages is

$$
c^{(\eta)}_m=\int_0^\infty e^{-a_mR_\eta(t)}\,dt,
$$

and $\mathbf c^{(\eta)}=(c^{(\eta)}_2,\dots,c^{(\eta)}_n)$. Let $\mathbf W_{n,b}=(W_{n,b,2},\dots,W_{n,b,n})$ be the fixed coefficient vectors of Terhorst and Song, which do not depend on $\eta$, and $\mathbf V_n=\sum_b\mathbf W_{n,b}$; they [represent](../class-length-representation.md) $L_{n,b}(\eta)=\langle\mathbf c^{(\eta)},\mathbf W_{n,b}\rangle$ and $L_n(\eta)=\langle\mathbf c^{(\eta)},\mathbf V_n\rangle$. Write $D(\eta\,\|\,\eta')\in[0,\infty]$ for the Kullback–Leibler divergence, in nats, from the SFS distribution $q^{(\eta)}_n$ to $q^{(\eta')}_n$.

**Theorem.** Let $\eta$ and $\eta'$ be two such histories, $t_c\ge0$ and $n\ge2$. If $\eta(t)=\eta'(t)$ for $0\le t\le t_c$ and $\eta(t)\le\eta'(u)$ for all $t,u>t_c$, then

$$
D(\eta\,\|\,\eta')\le\frac{\langle\mathbf c^{(\eta')}-\mathbf c^{(\eta)},\mathbf V_n\rangle}{L_n(\eta)}.
$$

## Remarks

The source's claims beyond the statement above have pages of their own: the [bottleneck family](../bottleneck-family.md) of $2^J$ piecewise-constant histories, the [bound on the differences of their first-coalescence means](../abs-first-coal-mean-sub-le.md), and the [divergence bound within the bottleneck family](../kl-div-site-law-bottleneck-le.md), which does not depend on $n$.

## Expansion

Use $q_{n,b}=\langle\mathbf c,\mathbf W_{n,b}\rangle/\langle\mathbf c,\mathbf V_n\rangle$ and $\log x\le x-1$ to bound $D\le\sum_b q^{(\eta)}_{n,b}\big(q^{(\eta)}_{n,b}/q^{(\eta')}_{n,b}-1\big)$. Under the stated ordering, coalescence under $\eta'$ is stochastically later after $t_c$, so each entry of $\mathbf c^{(\eta')}-\mathbf c^{(\eta)}$ is nonnegative, and the ratio of total lengths gives the bound.

## Sources

- Jonathan Terhorst and Yun S. Song, *Fundamental limits on the accuracy of demographic inference based on the sample frequency spectrum*, *Proceedings of the National Academy of Sciences* 112 (2015), 7677–7682, <https://doi.org/10.1073/pnas.1503717112>; preprint arXiv:1505.04228, <https://doi.org/10.48550/arXiv.1505.04228>. Numbering of the arXiv version: Theorem 1; setting in Section 2.
