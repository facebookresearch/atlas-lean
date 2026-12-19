# Conditional full support holds at stopping times

Let $(S_t)_{t \in [0, T]}$ be a continuous adapted $\mathbb R^d_{++}$-valued process. If $S$ has [conditional full support](conditional-full-support.md), then it has [strong conditional full support](strong-conditional-full-support.md). Conversely, strong conditional full support applied to the deterministic stopping times $\tau = t$ gives conditional full support, so the two conditions are equivalent.

## Depends on

- [Conditional full support and consistent price systems](conditional-full-support.md)
- [Strong conditional full support](strong-conditional-full-support.md)

## Proof depends on

- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Rational-time localization of a stopping-time path tube](rational-time-localization-of-a-stopping-time-path-tube.md)
- [Recentering a stopping-time path tube at a deterministic time](recentering-a-stopping-time-path-tube-at-a-deterministic-time.md)

## Expansion


If strong conditional full support fails at a stopping time $\tau$, the remaining step is to choose an $\mathcal F_\tau$-measurable normalized positive vector path $f$ and radius $\eta>0$ whose tube about the coordinatewise center $f(s-\tau)\odot S_\tau$ has zero conditional mass on an event $A\in\mathcal F_\tau$ of positive probability contained in $\{\tau<T\}$. The Appendix proof of Lemma 2.9 (p. 515) invokes Dellacherie and Meyer, *Probabilities and Potential*, Sections III.44–45, for this selection. Once the tube is selected, rational-time localization gives a deterministic rational $q<T$ and an event $A_q\subseteq A$ of positive probability in $\mathcal F_q$. On $A_q$, recentering gives a tube whose center and radius are known at time $q$. Its center starts at $S_q$, and staying in this tube after $q$ forces the full path from $\tau$ onward to lie in the original tube. Conditional full support at $q$ therefore gives positive probability to the recentered tube intersected with $A_q$, contradicting the zero probability of the original tube intersected with $A$ (p. 516).

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Lemma 2.9 and its proof in the Appendix.
