# The set of nodes without one-period no-arbitrage is polar

In a [nondominated discrete-time market](../robust-ftap-and-superhedging/nondominated-discrete-time-market.md) with stocks only (no options, $e = 0$), for $t \in \{0, \dots, T-1\}$ and $\omega \in \Omega_t$ write $\mathrm{NA}(\mathcal P_t(\omega))$ for the no-arbitrage condition of the one-period market with price increment $\Delta S_{t+1}(\omega, \cdot) = S_{t+1}(\omega, \cdot) - S_t(\omega)$ on $\Omega_1$ under $\mathcal P_t(\omega)$, as on the page on [measurable selection of one-period martingale measures](../quasi-sure-supports-and-measurable-martingale-measures/measurable-martingale-measure-selection.md). For $t \in \{0, \dots, T-1\}$ the set

$$N_t = \{\omega \in \Omega_t : \mathrm{NA}(\mathcal P_t(\omega)) \text{ fails}\}$$

is [universally measurable](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/universal-sigma-algebra.md), and if $\mathrm{NA}(\mathcal P)$ holds, then $N_t$ is $\mathcal P$-polar.

## Depends on

- [Nondominated discrete-time market and quasi-sure no-arbitrage](../robust-ftap-and-superhedging/nondominated-discrete-time-market.md)
- [Universal σ-algebra and universally measurable maps](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/universal-sigma-algebra.md)

## Proof depends on

- [Measurability of the quasi-sure support and of its polar cone](../quasi-sure-supports-and-measurable-martingale-measures/measurability-of-the-quasi-sure-support.md)
- [Jankov–von Neumann selection theorem](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/jankov-von-neumann-selection.md)
- [Borel modifications of universally measurable functions](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/borel-modifications-of-universally-measurable-functions.md)
- [Composition of universally measurable stochastic kernels](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/composition-of-universally-measurable-kernels.md)

## Expansion

A proof needs Rockafellar (1976), Proposition 1A, for measurability of a set defined by the polar cone; and a universally measurable Castaing representation of a closed-valued map together with the Borel graph of a Borel closed-valued map (Aliprantis and Border, *Infinite Dimensional Analysis*, Corollary 18.14 and Theorem 18.6), each on its own page linked here. Until these are in place, this page is not ready.

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 4.2, Lemma 4.6 and its proof (PDF pp. 21–22).
