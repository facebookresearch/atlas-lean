# Harrison-Pliska second fundamental theorem: completeness iff unique martingale measure

In an arbitrage-free market with finitely many states and trading dates, every contingent claim can be replicated by a self-financing strategy exactly when the equivalent martingale measure is unique. Completeness is thus a property of the set of pricing measures.

**Setting.** Let $\Omega$ be finite with $P(\{\omega\})>0$ for every $\omega$, trading dates $t=0,1,\dots,T$, and a filtration $(\mathcal{F}_t)$ with $\mathcal{F}_0$ trivial and $\mathcal{F}_T=2^\Omega$. Discounted prices $S_t\in\mathbb{R}^d$ are adapted. A strategy is a predictable process $H$ ($H_t$ is $\mathcal{F}_{t-1}$-measurable) and, with initial capital $x$, has terminal discounted wealth $x+\sum_{t=1}^T H_t\cdot(S_t-S_{t-1})$. Assume no arbitrage, so the set $\mathcal{M}^e(S)$ of [equivalent martingale measures](equivalent-martingale-measure.md) is nonempty. A claim is any random variable $F$ on $\Omega$; it is attainable if it equals the terminal wealth of some $(x,H)$, and the market is complete if every claim is attainable.

**Theorem (Harrison and Pliska 1981).** The market is complete if and only if $\mathcal{M}^e(S)=\{Q\}$ is a singleton. In that case every claim $F$ has the unique arbitrage-free discounted price $E_Q[F]$ and admits a predictable $H$ with

$$
F=E_Q[F]+\sum_{t=1}^T H_t\cdot(S_t-S_{t-1}).
$$

## Depends on

- [Equivalent (local/sigma-) martingale measure](equivalent-martingale-measure.md)

## Proof depends on

- [Equivalent (local/sigma-) martingale measure](equivalent-martingale-measure.md)

## Sources

- [Harrison and Pliska, Martingales and stochastic integrals in the theory of continuous trading (1981)](https://doi.org/10.1016/0304-4149(81)90026-0)
