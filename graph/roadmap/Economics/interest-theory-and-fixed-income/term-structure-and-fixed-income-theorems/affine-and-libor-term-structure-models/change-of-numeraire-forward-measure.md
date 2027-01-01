# Change of numeraire and the forward measure

Any positive traded asset can serve as numeraire: reweighting the risk-neutral measure by its discounted growth makes all prices in its units martingales, and with a zero-coupon bond as numeraire forward prices become expectations.

**Setting.** Let $\mathbb{Q}$ be an equivalent martingale measure for the money market $B$ on $[0,T^\ast]$, with $B_0=1$ and trivial $\mathcal{F}_0$, and $N$ a traded price process with $N_t>0$ and $N/B$ a $\mathbb{Q}$-martingale. Fix $T\le T^\ast$ and define $\mathbb{Q}^N$ on $\mathcal{F}_T$ by

$$
\frac{\mathrm{d}\mathbb{Q}^N}{\mathrm{d}\mathbb{Q}}=\frac{N_T}{N_0B_T}.
$$

**Theorem (Geman, El Karoui and Rochet 1995).** $\mathbb{Q}^N$ is a probability measure equivalent to $\mathbb{Q}$, and for every traded price process $V$ with $V/B$ a $\mathbb{Q}$-martingale, $V/N$ is a $\mathbb{Q}^N$-martingale on $[0,T]$. For an $\mathcal{F}_T$-measurable claim $X$ with $X/N_T\in L^1(\mathbb{Q}^N)$, define its value under the specified pricing measure by the following formula. It is a unique replication price when $X$ is replicated by a value process whose discounting by $B$ is a true $\mathbb{Q}$-martingale.

$$
V_t=N_t\,\mathbb{E}_{\mathbb{Q}^N}\Big[\frac{X}{N_T}\,\Big|\,\mathcal{F}_t\Big],\qquad 0\le t\le T .
$$

With $N=P(\cdot,T)$ this is the $T$-forward measure $\mathbb{Q}^T$: $V_t=P(t,T)\,\mathbb{E}_{\mathbb{Q}^T}[X\mid\mathcal{F}_t]$, and the forward price $V_t/P(t,T)$ is a $\mathbb{Q}^T$-martingale. If the short rate is deterministic then $\mathbb{Q}^T=\mathbb{Q}$ on $\mathcal{F}_T$.

**Proof idea.** Bayes' rule for conditional expectations with density process $N_t/(N_0B_t)$.

## Depends on

- [Zero-coupon bond price process](zero-coupon-bond-price-process.md)
- [Equivalent martingale measure](../../../asset-pricing-and-financial-risk/asset-pricing-and-microstructure/arbitrage-ftap-and-martingale-duality/equivalent-martingale-measure.md)

## Proof depends on

None.

## Sources

- [H. Geman, N. El Karoui and J.-C. Rochet, Changes of numéraire, changes of probability measure and option pricing, Journal of Applied Probability 32 (1995), 443-458](https://doi.org/10.2307/3215299)
