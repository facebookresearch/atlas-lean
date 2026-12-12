# Measurable selection of one-period martingale measures

In a [nondominated discrete-time market](../robust-ftap-and-superhedging/nondominated-discrete-time-market.md) with stocks only, fix $t \in \{0, \dots, T-1\}$ and write $\Delta S_{t+1}(\omega, \cdot) = S_{t+1}(\omega, \cdot) - S_t(\omega)$ for $\omega \in \Omega_t$. For a family $\mathcal R \subseteq \mathcal P(\Omega_1)$, $\mathrm{NA}(\mathcal R)$ at $\omega$ means that $y \in \mathbb R^d$ and $y \cdot \Delta S_{t+1}(\omega, \cdot) \ge 0$ $\mathcal R$-quasi surely imply $y \cdot \Delta S_{t+1}(\omega, \cdot) = 0$ $\mathcal R$-quasi surely. Let $P(\cdot) : \Omega_t \to \mathcal P(\Omega_1)$ be Borel, and let

$$\mathcal Q_t(\omega) := \{Q \in \mathcal P(\Omega_1) : Q \ll P' \text{ for some } P' \in \mathcal P_t(\omega),\ E_Q[\Delta S_{t+1}(\omega, \cdot)] = 0\}, \qquad \omega \in \Omega_t.$$

Then $\mathcal Q_t$ has an [analytic](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/analytic-set.md) graph, and there are [universally measurable](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/universal-sigma-algebra.md) maps $Q(\cdot), \hat P(\cdot) : \Omega_t \to \mathcal P(\Omega_1)$ such that, for all $\omega \in \Omega_t$:

1. $P(\omega) \ll Q(\omega) \ll \hat P(\omega)$;
2. $\hat P(\omega) \in \mathcal P_t(\omega)$ if $P(\omega) \in \mathcal P_t(\omega)$;
3. $Q(\omega) \in \mathcal Q_t(\omega)$ if $\mathrm{NA}(\mathcal P_t(\omega))$ holds at $\omega$ and $P(\omega) \in \mathcal P_t(\omega)$.

## Depends on

- [Nondominated discrete-time market and quasi-sure no-arbitrage](../robust-ftap-and-superhedging/nondominated-discrete-time-market.md)
- [Analytic sets](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/analytic-set.md)
- [Universal σ-algebra and universally measurable maps](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/universal-sigma-algebra.md)

## Proof depends on

- [Jointly Borel Radon–Nikodym derivatives](jointly-borel-radon-nikodym-derivatives.md)
- [Borel measurability of a stochastic kernel from a generating class](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/borel-measurability-of-stochastic-kernels.md)
- [Jankov–von Neumann selection theorem](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/jankov-von-neumann-selection.md)
- [Fundamental theorem in one-period nondominated markets](../one-period-nondominated-arbitrage-and-superhedging/one-period-fundamental-theorem.md)
- [Borel images and preimages of analytic sets](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/borel-images-and-preimages-of-analytic-sets.md)

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 4.2, Lemma 4.8 and its proof (PDF pp. 22–24).
