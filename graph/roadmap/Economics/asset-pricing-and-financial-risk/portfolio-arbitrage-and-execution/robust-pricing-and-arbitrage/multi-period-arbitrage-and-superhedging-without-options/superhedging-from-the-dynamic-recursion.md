# Superhedging from the dynamic programming recursion

In a [nondominated discrete-time market](../robust-ftap-and-superhedging/nondominated-discrete-time-market.md) with stocks only (no options), assume $\mathrm{NA}(\mathcal P)$, let $\varphi \ge 1$ be a random variable, let $\mathcal Q$ be the set of martingale measures of the market and $\mathcal Q_\varphi = \{Q \in \mathcal Q : E_Q[\varphi] < \infty\}$, and let $f : \Omega \to \mathbb R$ be [upper semianalytic](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/semianalytic-functions.md), bounded from above, with $|f| \le \varphi$. Then there is a trading strategy $H$ with

$$\sup_{Q \in \mathcal Q_\varphi} E_Q[f] + H \bullet S_T \ge f \quad \mathcal P\text{-quasi surely}.$$

## Depends on

- [Nondominated discrete-time market and quasi-sure no-arbitrage](../robust-ftap-and-superhedging/nondominated-discrete-time-market.md)
- [Lower and upper semianalytic functions](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/semianalytic-functions.md)

## Proof depends on

- [Measurable one-step superhedging](measurable-one-step-superhedging.md)
- [The set of nodes without one-period no-arbitrage is polar](nodes-without-no-arbitrage-are-polar.md)
- [ε-optimal measurable selectors for lower semianalytic functions](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/epsilon-optimal-analytically-measurable-selectors.md)
- [Measurable selection of one-period martingale measures](../quasi-sure-supports-and-measurable-martingale-measures/measurable-martingale-measure-selection.md)
- [Fundamental theorem in one-period nondominated markets](../one-period-nondominated-arbitrage-and-superhedging/one-period-fundamental-theorem.md)
- [Fundamental theorem without options](multi-period-fundamental-theorem-without-options.md)
- [Composition of universally measurable stochastic kernels](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/composition-of-universally-measurable-kernels.md)
- [Local, generalized and true martingales in discrete time](../one-period-nondominated-arbitrage-and-superhedging/local-and-generalized-martingales-in-discrete-time.md)
- [Martingale measures with an integrable weight](martingale-measures-with-an-integrable-weight.md)

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 4.3, Lemma 4.13 and its proof (PDF pp. 28–30); the proof reuses the construction in the proof of Theorem 4.5.
