# Fundamental theorem without options

In a [nondominated discrete-time market](../robust-ftap-and-superhedging/nondominated-discrete-time-market.md) with stocks only (no options, $e = 0$), for $t \in \{0, \dots, T-1\}$ and $\omega \in \Omega_t$ write $\mathrm{NA}(\mathcal P_t(\omega))$ for the no-arbitrage condition of the one-period market with price increment $\Delta S_{t+1}(\omega, \cdot) = S_{t+1}(\omega, \cdot) - S_t(\omega)$ on $\Omega_1$ under $\mathcal P_t(\omega)$, as on the page on [measurable selection of one-period martingale measures](../quasi-sure-supports-and-measurable-martingale-measures/measurable-martingale-measure-selection.md). Let

$$N_t = \{\omega \in \Omega_t : \mathrm{NA}(\mathcal P_t(\omega)) \text{ fails}\},$$

and let $\mathcal Q$ be the set of consistent martingale measures of the market. The following are equivalent:

1. $\mathrm{NA}(\mathcal P)$ holds;
2. $N_t$ is $\mathcal P$-polar for every $t \in \{0, \dots, T-1\}$;
3. for every $P \in \mathcal P$ there is $Q \in \mathcal Q$ with $P \ll Q$.

## Depends on

- [Nondominated discrete-time market and quasi-sure no-arbitrage](../robust-ftap-and-superhedging/nondominated-discrete-time-market.md)
- [Measurable selection of one-period martingale measures](../quasi-sure-supports-and-measurable-martingale-measures/measurable-martingale-measure-selection.md)

## Proof depends on

- [The set of nodes without one-period no-arbitrage is polar](nodes-without-no-arbitrage-are-polar.md)
- [Fundamental theorem in one-period nondominated markets](../one-period-nondominated-arbitrage-and-superhedging/one-period-fundamental-theorem.md)
- [Measurable selection of one-period martingale measures](../quasi-sure-supports-and-measurable-martingale-measures/measurable-martingale-measure-selection.md)
- [Borel modifications of universally measurable functions](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/borel-modifications-of-universally-measurable-functions.md)
- [Composition of universally measurable stochastic kernels](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/composition-of-universally-measurable-kernels.md)
- [Local, generalized and true martingales in discrete time](../one-period-nondominated-arbitrage-and-superhedging/local-and-generalized-martingales-in-discrete-time.md)
- [Martingale measures with an integrable weight](martingale-measures-with-an-integrable-weight.md)

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 4.2, Theorem 4.5 (setting at the start of Section 4.2) and its proof (PDF pp. 20 and 24).
