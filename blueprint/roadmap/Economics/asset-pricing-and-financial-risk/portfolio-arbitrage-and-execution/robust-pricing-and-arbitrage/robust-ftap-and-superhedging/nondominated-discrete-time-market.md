# Nondominated discrete-time market and quasi-sure no-arbitrage

Fix a horizon $T \in \mathbb N$ and a Polish space $\Omega_1$. For $t \in \{0, \dots, T\}$ let $\Omega_t = \Omega_1^t$ (with $\Omega_0$ a singleton), let $\mathcal F_t$ be the [universal completion](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/universal-sigma-algebra.md) of the Borel σ-field of $\Omega_t$, and put $(\Omega, \mathcal F) = (\Omega_T, \mathcal F_T)$, viewing each $\Omega_t$ as the first $t$ coordinates. Give the set $\mathcal P(\Omega_1)$ of Borel probability measures on $\Omega_1$ the weak topology, in which it is a [Polish space](../../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md). For each $t \le T - 1$ and $\omega \in \Omega_t$ a nonempty convex set $\mathcal P_t(\omega) \subseteq \mathcal P(\Omega_1)$ is given whose graph $\{(\omega, P) : P \in \mathcal P_t(\omega)\}$ is an [analytic subset](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/analytic-set.md) of $\Omega_t \times \mathcal P(\Omega_1)$. A *selector* of $\mathcal P_t$ is a [universally measurable](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/universal-sigma-algebra.md) map $P_t : \Omega_t \to \mathcal P(\Omega_1)$ with $P_t(\omega) \in \mathcal P_t(\omega)$ for every $\omega$; it is a [universally measurable stochastic kernel](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/universally-measurable-stochastic-kernels.md). The set of *models* $\mathcal P$ consists of the measures $P_0 \otimes P_1 \otimes \cdots \otimes P_{T-1}$ on $\Omega$ given by the [composition of the kernels](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/composition-of-universally-measurable-kernels.md) $P_0, \dots, P_{T-1}$ for selectors $P_t$ of $\mathcal P_t$, each extended to $\mathcal F$ by completion.

A set is *$\mathcal P$-polar* if it is contained in some $A \in \mathcal F$ with $P(A) = 0$ for every $P \in \mathcal P$; a property holds *$\mathcal P$-quasi surely* (q.s.) if it holds outside a $\mathcal P$-polar set.

Discounted prices of $d$ stocks are Borel maps $S_t : \Omega_t \to \mathbb R^d$, $t = 0, \dots, T$. A trading strategy is an $\mathbb R^d$-valued process $H = (H_1, \dots, H_T)$ with $H_t$ $\mathcal F_{t-1}$-measurable, with gains $H \bullet S_T = \sum_{u=1}^T H_u \cdot (S_u - S_{u-1})$. In addition, $e \ge 0$ options $g = (g^1, \dots, g^e)$, Borel functions on $\Omega$, can be bought or sold at time $0$ at price $0$; a static position $h \in \mathbb R^e$ pays $h g = \sum_i h_i g^i$. A pair $(H, h)$ is a semistatic strategy.

The market satisfies $\mathrm{NA}(\mathcal P)$ if for every semistatic strategy $(H, h)$, $H \bullet S_T + h g \ge 0$ $\mathcal P$-q.s. implies $H \bullet S_T + h g = 0$ $\mathcal P$-q.s. The set of *consistent martingale measures* is

$$\mathcal Q = \{Q : Q \ll P \text{ for some } P \in \mathcal P,\ S \text{ is a } Q\text{-}\text{[martingale](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)} \text{ for } (\mathcal F_t),\ E_Q[g^i] = 0 \text{ for } i = 1, \dots, e\},$$

where $Q$ ranges over probability measures on $\mathcal F$, and expectations of a measurable $f : \Omega \to [-\infty, \infty]$ are $E_Q[f] = E_Q[f^+] - E_Q[f^-]$ with the convention $\infty - \infty = -\infty$.

## Depends on

- [Universal σ-algebra and universally measurable maps](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/universal-sigma-algebra.md)
- [Analytic sets](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/analytic-set.md)
- [Universally measurable stochastic kernels](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/universally-measurable-stochastic-kernels.md)
- [Composition of universally measurable stochastic kernels](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/composition-of-universally-measurable-kernels.md)
- [Probability measures on a Polish space form a Polish space](../../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md)
- [Martingales, submartingales and supermartingales](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 1.1 (universal completion, polar sets, quasi-sure, the convention (1.1)) and Section 1.2 (the model, the set $\mathcal P$ in (1.2), Definition 1.1, the set $\mathcal Q$ in (1.3)).
