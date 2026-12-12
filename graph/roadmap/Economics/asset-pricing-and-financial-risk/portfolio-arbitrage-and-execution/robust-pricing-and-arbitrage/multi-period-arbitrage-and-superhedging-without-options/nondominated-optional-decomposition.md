# Nondominated optional decomposition

In a [nondominated discrete-time market](../robust-ftap-and-superhedging/nondominated-discrete-time-market.md) with stocks only (no options), assume $\mathrm{NA}(\mathcal P)$ and let $\mathcal Q$ be the set of martingale measures of the market. Let $V = (V_t)_{t = 0, \dots, T}$ be an adapted process such that $V_t$ is [upper semianalytic](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/semianalytic-functions.md) and $Q$-integrable for every $Q \in \mathcal Q$ and $t \in \{1, \dots, T\}$. The following are equivalent:

1. $V$ is a supermartingale under every $Q \in \mathcal Q$;
2. there are a trading strategy $H$ and an adapted increasing process $K$ with $K_0 = 0$ such that $V_t = V_0 + H \bullet S_t - K_t$ $\mathcal P$-quasi surely for $t \in \{0, 1, \dots, T\}$.

## Depends on

- [Nondominated discrete-time market and quasi-sure no-arbitrage](../robust-ftap-and-superhedging/nondominated-discrete-time-market.md)
- [Lower and upper semianalytic functions](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/semianalytic-functions.md)

## Proof depends on

- [Local, generalized and true martingales in discrete time](../one-period-nondominated-arbitrage-and-superhedging/local-and-generalized-martingales-in-discrete-time.md)
- [Measurable one-step superhedging](measurable-one-step-superhedging.md)
- [The set of nodes without one-period no-arbitrage is polar](nodes-without-no-arbitrage-are-polar.md)
- [ε-optimal measurable selectors for lower semianalytic functions](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/epsilon-optimal-analytically-measurable-selectors.md)
- [Measurable selection of one-period martingale measures](../quasi-sure-supports-and-measurable-martingale-measures/measurable-martingale-measure-selection.md)
- [Composition of universally measurable stochastic kernels](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/composition-of-universally-measurable-kernels.md)
- [Fundamental theorem without options](multi-period-fundamental-theorem-without-options.md)

## Proof route

The proof uses a conditional version of Lemma A.3: given a martingale measure, a second martingale measure that agrees with it on $\mathcal F_t$ and has a larger conditional expectation of $V_{t+1}$ given $\mathcal F_t$.

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 6, Theorem 6.1 and its proof (PDF pp. 33–35).
