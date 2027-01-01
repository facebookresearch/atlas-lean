# One-period no-arbitrage and polar-cone symmetry

**Lemma (Bouchard–Nutz, equation (4.4)).** In a stocks-only nondominated discrete-time market with $d$ stocks and horizon $T$, fix a time $0\le t<T$ and a history $\omega\in\Omega_t$. Write $X^\omega(u)=S_{t+1}(\omega,u)-S_t(\omega)$ for the price increment at the next state $u\in\Omega_1$. Let $\Lambda(\omega)$ be the smallest closed subset of $\mathbb R^d$ containing $X^\omega$ almost surely under each local law $P\in\mathcal P_t(\omega)$, and use the positive polar cone

$$K(\omega)=\{y\in\mathbb R^d:\langle y,x\rangle\ge 0\text{ for every }x\in\Lambda(\omega)\}.$$

Then $\mathrm{NA}(\mathcal P_t(\omega))$ holds if and only if $K(\omega)=-K(\omega)$, where $-K(\omega)=\{-y:y\in K(\omega)\}$. Here one-period no-arbitrage means that any direction whose gain is nonnegative almost surely under every local law has zero gain almost surely under every local law.

By the support identity (4.3), membership of $y$ in $K(\omega)$ is equivalent to nonnegativity of its gain under every local law. If the cone is symmetric, the opposite gain is also nonnegative under every local law. If $y$ lies in the cone but $-y$ does not, the gain is strictly positive with positive probability under at least one local law.

## Depends on

- [Nondominated discrete-time market and quasi-sure no-arbitrage](../robust-ftap-and-superhedging/nondominated-discrete-time-market.md)

## Proof depends on

- [Measurability of the quasi-sure support and of its polar cone](../quasi-sure-supports-and-measurable-martingale-measures/measurability-of-the-quasi-sure-support.md)

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 4.2, proof of Lemma 4.6, equation (4.4), p. 842; proof of Lemma 4.3, p. 841, for the support identity (4.3).
