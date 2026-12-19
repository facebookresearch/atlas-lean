# Castaing representation of the one-period polar cone

**Lemma (Bouchard–Nutz, proof of Lemma 4.6).** In a stocks-only nondominated discrete-time market with $d$ stocks and horizon $T$, fix $0\le t<T$. At each history $\omega\in\Omega_t$, let $\Lambda(\omega)$ be the smallest closed subset of $\mathbb R^d$ containing the next price increment $S_{t+1}(\omega,\cdot)-S_t(\omega)$ almost surely under every local law in $\mathcal P_t(\omega)$. Let $K(\omega)$ be its positive polar cone, consisting of all $y\in\mathbb R^d$ with $\langle y,x\rangle\ge 0$ for every $x\in\Lambda(\omega)$.

There are universally measurable maps $y_n:\Omega_t\to\mathbb R^d$, indexed by $n\ge 1$, such that at every history $\omega$ each $y_n(\omega)$ belongs to $K(\omega)$ and

$$K(\omega)=\overline{\{y_n(\omega):n\ge 1\}},$$

where the closure is in the Euclidean topology. This sequence is a Castaing representation of the cone.

## Depends on

- [Nondominated discrete-time market and quasi-sure no-arbitrage](../robust-ftap-and-superhedging/nondominated-discrete-time-market.md)
- [Universal σ-algebra and universally measurable maps](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/universal-sigma-algebra.md)

## Proof depends on

- [Measurability of the quasi-sure support and of its polar cone](../quasi-sure-supports-and-measurable-martingale-measures/measurability-of-the-quasi-sure-support.md)

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 4.2, proof of Lemma 4.6, p. 842, application of Aliprantis and Border, Corollary 18.14, immediately before (4.5).
