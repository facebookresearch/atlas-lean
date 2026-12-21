# Local, generalized and true martingales in discrete time

Let $(\Omega, \mathcal F, P)$ be a probability space with a [filtration](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) $(\mathcal F_t)_{t = 0, \dots, T}$. For a random variable $X$ with values in $[-\infty, \infty]$, the generalized [conditional expectation](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md) is

$$E[X \mid \mathcal F_t] := \lim_n E[X^+ \wedge n \mid \mathcal F_t] - \lim_n E[X^- \wedge n \mid \mathcal F_t]$$

with $\infty - \infty = -\infty$. An adapted real process $M$ is a *generalized martingale* if $E[M_{t+1} \mid \mathcal F_t] = M_t$ $P$-a.s. in this sense for $t = 0, \dots, T-1$. It is a *local martingale* (as in Prokaj and Ruf, Definition 2.1; as $M_0 = 0$, their factor $\mathbf 1_{\{\tau_n > 0\}}$ changes nothing) if there are stopping times $\tau_n$ with values in $\{0, \dots, T\} \cup \{\infty\}$, increasing to $\infty$, such that each stopped process $(M_{t \wedge \tau_n})_t$ is a [martingale](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md).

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

- [Discrete-time local martingales are exactly the generalized martingales](discrete-time-local-martingales-are-generalized-martingales.md)
- [Taking out what is known](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)
- [Monotone convergence theorem](../../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Fatou's lemma](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Dominated convergence theorem for nonnegative functions](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Appendix, definition of generalized martingales and Lemma A.1 (PDF p. 35).
- V. Prokaj and J. Ruf, "Local martingales in discrete time", *Electronic Communications in Probability*, 2018, <https://doi.org/10.1214/18-ECP133> (not read; unverified). Accepted version: arXiv:1701.04025v2, <https://arxiv.org/abs/1701.04025v2>, Definition 2.1 (p. 2): the definition of local martingales.
- J. Jacod and A. N. Shiryaev, "Local martingales and the fundamental asset pricing theorems in the discrete-time case", *Finance and Stochastics* 2:259–273, 1998, <https://doi.org/10.1007/s007800050040> (not read; unverified): the work the first source refers to for background and for the proof of its Lemma A.1.
