# Martingale inequalities from pathwise inequalities

In the model-free canonical market of the page on [model-free and single-model markets](canonical-and-single-model-markets.md) ($\Omega = (\mathbb R^d)^T$, $S$ the coordinate process started at a fixed $S_0$, every probability measure a model, no options), let $\mathcal Q$ be the set of probability measures on $\Omega$ under which $S$ is a martingale for its filtration. Let $f : \Omega \to \mathbb R$ be [upper semianalytic](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/semianalytic-functions.md) and $a \in \mathbb R$. The following are equivalent:

1. $E_Q[f] \le a$ for every $Q \in \mathcal Q$;
2. there is a trading strategy $H$ with $f(\omega) \le a + H \bullet S_T(\omega)$ for every $\omega \in \Omega$.

The set $\mathcal Q$ is the set of laws of martingales $M = (M_0, M_1, \dots, M_T)$ with $M_0 = S_0$, so condition 1 says that $E[f(M_1, \dots, M_T)] \le a$ for every such martingale.

## Depends on

- [Model-free and single-model markets as nondominated markets](canonical-and-single-model-markets.md)
- [Lower and upper semianalytic functions](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/semianalytic-functions.md)

## Proof depends on

- [Model-free and single-model markets as nondominated markets](canonical-and-single-model-markets.md)
- [Superhedging duality in nondominated discrete-time models](robust-superhedging-theorem.md)
- [Superhedging bounds expectations under local martingale measures](../one-period-nondominated-arbitrage-and-superhedging/superhedging-bound-under-local-martingale-measures.md)

## Proof

Every probability measure on $\Omega$ is a model, so the consistent martingale measures of this market are exactly $\mathcal Q$. If 2 holds and $Q \in \mathcal Q$, then $S - S_0$ is a $Q$-martingale, hence a local martingale, and $f \le a + H \bullet S_T$ holds $Q$-almost surely, so $E_Q[f] \le a$ by the bound under local martingale measures. If 1 holds, the market satisfies $\mathrm{NA}(\mathcal P)$ by the linked page, so the superhedging duality gives $\pi(f) = \sup_{Q \in \mathcal Q} E_Q[f] \le a$ and a strategy $H$ with $\pi(f) + H \bullet S_T \ge f$ $\mathcal P$-quasi surely. In this market quasi surely means at every point, so $f \le \pi(f) + H \bullet S_T \le a + H \bullet S_T$ on all of $\Omega$.

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 1.2, Remark 1.4 (PDF p. 7), in the canonical setting of Example 1.2.
