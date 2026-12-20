# Strong conditional full support

Let $(S_t)_{t \in [0, T]}$ be a continuous adapted $\mathbb R^d_{++}$-valued process on a filtered probability space satisfying the standing assumptions of the page on [conditional full support](conditional-full-support.md), and put $S_t := S_T$ for $t > T$. For a $[0, T]$-valued [stopping time](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) $\tau$, let $\mu_\tau(\cdot, \omega)$ be a [regular conditional distribution](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md), given $\mathcal F_\tau$, of the $C^+[0, T]$-valued path $(S_{\tau + s})_{s \in [0, T]}$.

$S$ has *strong conditional full support* (SCFS) if for every $[0, T]$-valued stopping time $\tau$ such a regular conditional distribution exists and, for almost every $\omega \in \{\tau < T\}$, every path $f \in C^+_{S_\tau(\omega)}[0, T - \tau(\omega)]$ and every $\eta > 0$,

$$\mu_\tau(B_{f, \eta}(\omega), \omega) > 0, \qquad B_{f, \eta}(\omega) = \Bigl\{g \in C^+[0, T] : g(0) = S_\tau(\omega),\ \sup_{s \in [0, T - \tau(\omega)]} |f(s) - g(s)| < \eta\Bigr\}.$$

In words, conditional full support holds at stopping times as well as at deterministic times.

## Depends on

- [Conditional full support and consistent price systems](conditional-full-support.md)
- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Section 2.2, Definition 2.8.
