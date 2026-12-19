# Vind blocking by coalitions of any given size

Vind showed that in an atomless economy the size of blocking coalitions is irrelevant: an allocation that can be blocked at all can be blocked by a coalition of any prescribed measure strictly between zero and one.

**Setting.** An atomless exchange economy has a complete atomless probability space of traders $(T,\mathcal{T},\mu)$, $\ell$ commodities, an integrable endowment $\omega:T\to\mathbb{R}^{\ell}_{+}$ with $\int_T\omega\,d\mu\gg 0$, and for each $t$ a complete, transitive, continuous preference $\succsim_t$ on $\mathbb{R}^{\ell}_{+}$ that is strongly monotone ($y\ge x$, $y\neq x$ imply $y\succ_t x$) and measurable in $t$. An allocation is an integrable $x:T\to\mathbb{R}^{\ell}_{+}$ with $\int_T x\,d\mu=\int_T\omega\,d\mu$. A coalition $S\in\mathcal{T}$ with $\mu(S)>0$ blocks $x$ if some integrable $y$ on $S$ has $\int_S y\,d\mu=\int_S\omega\,d\mu$ and $y(t)\succ_t x(t)$ for almost every $t\in S$. An allocation is competitive if for some $p\in\mathbb{R}^{\ell}_{+}\setminus\{0\}$ and almost every $t$, $x(t)$ is $\succsim_t$-maximal in $\{z\in\mathbb{R}^{\ell}_{+}:p\cdot z\le p\cdot\omega(t)\}$.

**Theorem (Vind 1972).** If an allocation $x$ is blocked by some coalition, then for every $\alpha$ with $0<\alpha<1$ there is a coalition $S_\alpha$ with

$$
\mu(S_\alpha)=\alpha
$$

that blocks $x$.

The case $\alpha=1$ is excluded: blocking by $T$ itself means that $x$ is not Pareto optimal, which need not follow.

## Depends on

None.

## Proof depends on

None.

## Expansion

- For $\alpha$ below the measure of a given blocking coalition $S$, apply Lyapunov's convexity theorem to the atomless vector measure $E\mapsto(\mu(E),\int_E(y-\omega)\,d\mu)$ on $S$ to find $E\subseteq S$ of measure $\alpha$ with zero net trade.
- For larger $\alpha$, first use continuity and strong monotonicity to free a positive surplus inside $S$, then distribute it to a subcoalition of $T\setminus S$ whose members receive slightly more than $x$.
- Choose that subcoalition with Lyapunov's theorem so that total measure equals $\alpha$ and the resource constraint holds.

## Sources

- [Vind (1972), A Third Remark on the Core of an Atomless Economy, Econometrica 40, 585-586](https://doi.org/10.2307/1913188)
