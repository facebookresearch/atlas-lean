# Measurable one-step superhedging

In a [nondominated discrete-time market](../robust-ftap-and-superhedging/nondominated-discrete-time-market.md) with stocks only (no options, $e = 0$), for $t \in \{0, \dots, T-1\}$ and $\omega \in \Omega_t$ write $\mathrm{NA}(\mathcal P_t(\omega))$ for the no-arbitrage condition of the one-period market with price increment $\Delta S_{t+1}(\omega, \cdot) = S_{t+1}(\omega, \cdot) - S_t(\omega)$ on $\Omega_1$ under $\mathcal P_t(\omega)$, as on the page on [measurable selection of one-period martingale measures](../quasi-sure-supports-and-measurable-martingale-measures/measurable-martingale-measure-selection.md). Let $\mathcal Q_t(\omega)$ be the set of martingale measures of that one-period market, as on the page on [measurable selection of one-period martingale measures](../quasi-sure-supports-and-measurable-martingale-measures/measurable-martingale-measure-selection.md). Assume $\mathrm{NA}(\mathcal P)$ and let $f : \Omega_t \times \Omega_1 \to [-\infty, \infty]$ be [upper semianalytic](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/semianalytic-functions.md). Then

$$\mathcal E_t(f)(\omega) := \sup_{Q \in \mathcal Q_t(\omega)} E_Q[f(\omega, \cdot)], \qquad \omega \in \Omega_t,$$

defines an upper semianalytic function $\mathcal E_t(f) : \Omega_t \to [-\infty, \infty]$, where $E_Q[g] = E_Q[g^+] - E_Q[g^-]$ with $\infty - \infty = -\infty$ and $\sup \emptyset = -\infty$. Moreover, there is a [universally measurable](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/universal-sigma-algebra.md) $y : \Omega_t \to \mathbb R^d$ such that

$$\mathcal E_t(f)(\omega) + y(\omega) \cdot \Delta S_{t+1}(\omega, \cdot) \ge f(\omega, \cdot) \quad \mathcal P_t(\omega)\text{-quasi surely}$$

for every $\omega \in \Omega_t$ such that $\mathrm{NA}(\mathcal P_t(\omega))$ holds and $f(\omega, \cdot) > -\infty$ $\mathcal P_t(\omega)$-quasi surely. When $\mathcal Q_t(\omega)$ is empty, which can happen only where $\mathrm{NA}(\mathcal P_t(\omega))$ fails, this page uses the convention $\sup \emptyset = -\infty$.

## Depends on

- [Measurable selection of one-period martingale measures](../quasi-sure-supports-and-measurable-martingale-measures/measurable-martingale-measure-selection.md)
- [Lower and upper semianalytic functions](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/semianalytic-functions.md)
- [Universal σ-algebra and universally measurable maps](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/universal-sigma-algebra.md)

## Proof depends on

- [Borel measurability of a stochastic kernel from a generating class](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/borel-measurability-of-stochastic-kernels.md)
- [Integrating a lower semianalytic function against a stochastic kernel](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/integration-of-lower-semianalytic-functions.md)
- [Projection theorem for semianalytic functions](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/projection-theorem-for-semianalytic-functions.md)
- [Measurable selection of one-period martingale measures](../quasi-sure-supports-and-measurable-martingale-measures/measurable-martingale-measure-selection.md)
- [Superhedging duality in one-period nondominated markets](../one-period-nondominated-arbitrage-and-superhedging/one-period-superhedging-duality.md)
- [Fundamental theorem in one-period nondominated markets](../one-period-nondominated-arbitrage-and-superhedging/one-period-fundamental-theorem.md)
- [Martingale measures with an integrable weight](martingale-measures-with-an-integrable-weight.md)
- [A probability with bounded density integrating countably many random variables](../one-period-nondominated-arbitrage-and-superhedging/bounded-density-integrating-countably-many-variables.md)
- [Projection and measurable selection for Suslin sets over the universal σ-algebra](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/projection-and-selection-for-suslin-sets-over-the-universal-sigma-algebra.md)
- Joint measurability of $(y, \omega) \mapsto \Theta_y(\omega) \wedge m$ in $\mathcal B(\mathbb R^d) \otimes \mathcal U(\Omega_t)$, listed under `## Expansion`.

## Expansion

This page becomes ready once a valid joint-measurability prerequisite for $(y, \omega) \mapsto \Theta_y(\omega) \wedge m$ in $\mathcal B(\mathbb R^d) \otimes \mathcal U(\Omega_t)$ is stated and linked (Bouchard and Nutz invoke Lemma 4.12, which does not hold for arbitrary lower semicontinuous integrands on general measurable spaces).

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 4.3, Lemma 4.10 and its proof (PDF pp. 25–28).
