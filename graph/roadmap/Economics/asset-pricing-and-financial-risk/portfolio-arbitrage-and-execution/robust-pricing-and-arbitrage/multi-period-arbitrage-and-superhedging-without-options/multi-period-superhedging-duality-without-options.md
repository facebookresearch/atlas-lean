# Superhedging duality without options

In a [nondominated discrete-time market](../robust-ftap-and-superhedging/nondominated-discrete-time-market.md) with stocks only (no options), assume $\mathrm{NA}(\mathcal P)$, let $\varphi \ge 1$ be a random variable, let $\mathcal Q$ be the set of martingale measures of the market and $\mathcal Q_\varphi = \{Q \in \mathcal Q : E_Q[\varphi] < \infty\}$, and let $f : \Omega \to \mathbb R$ be [upper semianalytic](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/semianalytic-functions.md) with $|f| \le \varphi$. Then

$$\sup_{Q \in \mathcal Q_\varphi} E_Q[f] = \pi(f) := \inf\{x \in \mathbb R : x + H \bullet S_T \ge f\ \mathcal P\text{-q.s. for some trading strategy } H\},$$

with $\inf \emptyset = +\infty$.

## Depends on

- [Nondominated discrete-time market and quasi-sure no-arbitrage](../robust-ftap-and-superhedging/nondominated-discrete-time-market.md)
- [Lower and upper semianalytic functions](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/semianalytic-functions.md)

## Proof depends on

- [Superhedging from the dynamic programming recursion](superhedging-from-the-dynamic-recursion.md)
- [Superhedging bounds expectations under local martingale measures](../one-period-nondominated-arbitrage-and-superhedging/superhedging-bound-under-local-martingale-measures.md)
- [Closedness of superhedgeable claims under quasi-sure convergence](../one-period-nondominated-arbitrage-and-superhedging/closedness-of-superhedgeable-claims.md)
- [Monotone convergence theorem](../../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 4.3, Theorem 4.9 (definition of $\mathcal Q_\varphi$ before it) and its proof (PDF pp. 25 and 30); the proof's reduction to $f$ bounded from above is the argument after (3.4) in the proof of Theorem 3.4.
