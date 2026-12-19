# A Borel graph version of the one-period polar cone

**Lemma (Bouchard–Nutz, proof of Lemma 4.6, equation (4.5)).** In a stocks-only nondominated discrete-time market with $d$ stocks and horizon $T$, fix $0\le t<T$ and an admissible product law $P^*\in\mathcal P$. Let $\mu$ be its marginal on the history space $\Omega_t$. At each history $\omega$, let $K(\omega)$ be the positive polar cone of the quasi-sure support of $S_{t+1}(\omega,\cdot)-S_t(\omega)$ under the local laws $\mathcal P_t(\omega)$: its elements are the vectors with nonnegative inner product against every point of that support.

There exists a set-valued map $K^*$ on $\Omega_t$ with nonempty closed values in $\mathbb R^d$ such that $K^*(\omega)=K(\omega)$ for $\mu$-almost every $\omega$. For every open $U\subseteq\mathbb R^d$, the set $\{\omega:K^*(\omega)\cap U\ne\varnothing\}$ is Borel, and the graph

$$\{(\omega,y)\in\Omega_t\times\mathbb R^d:y\in K^*(\omega)\}$$

is Borel. The construction replaces each selector in a Castaing representation by a Borel version for $\mu$, then takes the closure of the resulting selector values at each history. Since the sequence is countable, the replacements agree with the original selectors simultaneously outside a single $\mu$-null set.

## Depends on

- [Nondominated discrete-time market and quasi-sure no-arbitrage](../robust-ftap-and-superhedging/nondominated-discrete-time-market.md)
- [Measurability of the quasi-sure support and of its polar cone](../quasi-sure-supports-and-measurable-martingale-measures/measurability-of-the-quasi-sure-support.md)

## Proof depends on

- [Castaing representation of the one-period polar cone](castaing-representation-of-the-one-period-polar-cone.md)
- [Borel modifications of universally measurable functions](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/borel-modifications-of-universally-measurable-functions.md)

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 4.2, proof of Lemma 4.6, p. 842, equation (4.5) and the immediately following Borel graph assertion invoking Aliprantis and Border, Theorem 18.6.
