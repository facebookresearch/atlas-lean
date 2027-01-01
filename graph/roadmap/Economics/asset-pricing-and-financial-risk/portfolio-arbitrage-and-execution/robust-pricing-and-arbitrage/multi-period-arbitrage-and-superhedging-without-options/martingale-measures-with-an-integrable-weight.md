# Martingale measures with an integrable weight

Let $(\Omega, \mathcal F)$ be a measurable space with a filtration $(\mathcal F_t)_{t = 0, \dots, T}$ and an adapted $\mathbb R^d$-valued process $S$. Let $Q$ be a [probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md) under which $S - S_0$ is a [local martingale](../one-period-nondominated-arbitrage-and-superhedging/local-and-generalized-martingales-in-discrete-time.md), let $\varphi \ge 1$ be a random variable, and let $f$ be a real random variable with $|f| \le \varphi$. Write $E_Q[f] = E_Q[f^+] - E_Q[f^-]$ with $\infty - \infty = -\infty$. Then there are probability measures $Q'$ equivalent to $Q$ under which $S$ is a martingale and $E_{Q'}[\varphi] < \infty$, and the supremum of $E_{Q'}[f]$ over all of them is at least $E_Q[f]$.

The source states more: that a single such $Q'$ has $E_{Q'}[f] \ge E_Q[f]$. As stated this is false. Take $S = 0$ and $f = \varphi = N$ with $N$ a positive-integer-valued variable and $E_Q[N] = \infty$: every $Q'$ that integrates $\varphi$ gives $f$ a finite expectation. A single measure exists under a further condition, for example when $E_Q[f]$ is smaller than the supremum or the supremum is attained.

## Depends on

- [Local, generalized and true martingales in discrete time](../one-period-nondominated-arbitrage-and-superhedging/local-and-generalized-martingales-in-discrete-time.md)
- [Probability measures](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [A probability with bounded density integrating countably many random variables](../one-period-nondominated-arbitrage-and-superhedging/bounded-density-integrating-countably-many-variables.md)
- [Superhedging bounds expectations under local martingale measures](../one-period-nondominated-arbitrage-and-superhedging/superhedging-bound-under-local-martingale-measures.md)
- [Weighted superhedging bound under a reference measure](weighted-superhedging-bound-under-a-reference-measure.md)

## Expansion


The [weighted superhedging bound](weighted-superhedging-bound-under-a-reference-measure.md) states the upper bound on the superhedging price by expectations under equivalent martingale measures that integrate $\varphi$. The [weighted dual-space lemma](dual-of-weighted-l1.md) identifies the densities used to obtain weight integrability, but the full separation argument remains to be supplied. The supremum comparison does not give a single measure: if $E_Q[f]$ equals a finite supremum, a measure attaining that value is needed, and a value of $+\infty$ is never attained, since every measure integrating $\varphi$ gives $f$ a finite expectation.

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Appendix, Lemma A.3 and its proof (PDF p. 36).
