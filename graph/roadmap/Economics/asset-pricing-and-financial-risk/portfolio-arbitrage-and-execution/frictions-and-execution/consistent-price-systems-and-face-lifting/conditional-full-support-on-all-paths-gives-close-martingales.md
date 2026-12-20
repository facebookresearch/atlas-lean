# Conditional full support on all paths gives uniformly close martingales

Let $(S_t)_{t \in [0, T]}$ be a real-valued adapted process with continuous paths on a filtered probability space satisfying the standing assumptions of the page on [conditional full support](conditional-full-support.md), such that for every $t \in [0, T)$ the support of a [regular conditional distribution](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md) of the path $S|_{[t, T]}$ given $\mathcal F_t$ is almost surely the set $C_{S_t}[t, T]$ of all real continuous paths on $[t, T]$ starting at $S_t$. Then for every $\varepsilon > 0$ there are a probability $Q$ equivalent to $P$ and a $Q$-martingale $(M_t)_{t \in [0, T]}$ with $|S_t - M_t| \le \varepsilon$ almost surely for every $t \in [0, T]$.

## Depends on

- [Conditional full support and consistent price systems](conditional-full-support.md)
- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Martingales, submartingales and supermartingales](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)

## Proof depends on

- [Conditional full support gives consistent price systems for one risky asset](conditional-full-support-gives-consistent-prices.md)

## Proof route

The proof runs the proof of the one-asset theorem on an arithmetic grid instead of a geometric one (Remark 2.10), with arithmetic-grid versions of the random walk with retirement and of its martingale-measure and integrable-maximum lemmas, and versions of the stopping-time lemma and of the positive-step lemma for real-valued paths.

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Remark 2.10 and Theorem 2.11.
