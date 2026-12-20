# Local, generalized and true martingales in discrete time

Let $(\Omega, \mathcal F, P)$ be a probability space with a [filtration](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) $(\mathcal F_t)_{t = 0, \dots, T}$. For a random variable $X$ with values in $[-\infty, \infty]$, the generalized [conditional expectation](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md) is

$$E[X \mid \mathcal F_t] := \lim_n E[X^+ \wedge n \mid \mathcal F_t] - \lim_n E[X^- \wedge n \mid \mathcal F_t]$$

with $\infty - \infty = -\infty$. An adapted real process $M$ is a *generalized martingale* if $E[M_{t+1} \mid \mathcal F_t] = M_t$ $P$-a.s. in this sense for $t = 0, \dots, T-1$. It is a *local martingale* (the standard notion; the source refers to Jacod and Shiryaev for definitions) if there are stopping times $\tau_n$ with values in $\{0, \dots, T\} \cup \{\infty\}$, increasing to $\infty$, such that each stopped process $(M_{t \wedge \tau_n})_t$ is a [martingale](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md).

Let $M$ be adapted with $M_0 = 0$. The following are equivalent:

1. $M$ is a local martingale;
2. $H \bullet M = (\sum_{u \le t} H_u (M_u - M_{u-1}))_t$ is a local martingale for every [predictable](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/predictable-sequence.md) process $H$;
3. $M$ is a generalized martingale.

If $E[M_T^-] < \infty$, these are also equivalent to: $M$ is a martingale.

## Depends on

- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Conditional expectation](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Martingales](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)
- [Predictable sequences](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/predictable-sequence.md)

## Proof depends on

Jacod and Shiryaev, "Local martingales and the fundamental asset pricing theorems in the discrete-time case" (*Finance and Stochastics* 2, 1998).

## Expansion

A proof needs this equivalence from Jacod and Shiryaev (1998), on its own page with its proof, linked here. Until it is in place, this page is not ready.

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Appendix, definition of generalized martingales and Lemma A.1 (PDF p. 35).
