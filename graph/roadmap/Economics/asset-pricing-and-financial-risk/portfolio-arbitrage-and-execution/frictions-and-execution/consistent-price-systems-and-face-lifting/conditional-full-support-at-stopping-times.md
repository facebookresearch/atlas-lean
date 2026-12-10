# Conditional full support holds at stopping times

Let $(S_t)_{t \in [0, T]}$ be a continuous adapted $\mathbb R^d_{++}$-valued process. If $S$ has [conditional full support](conditional-full-support.md), then it has [strong conditional full support](strong-conditional-full-support.md). Conversely, strong conditional full support applied to the deterministic stopping times $\tau = t$ gives conditional full support, so the two conditions are equivalent.

## Depends on

- [Conditional full support and consistent price systems](conditional-full-support.md)
- [Strong conditional full support](strong-conditional-full-support.md)

## Proof depends on

- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Expansion

The proof proceeds by contradiction. A proof must establish: if a tube of paths around $f_\omega$ has conditional probability zero on a set $A \in \mathcal F_\tau$ of positive probability, then $(f_\omega, \eta_\omega)$ can be chosen measurably in $\omega$, by the measurable selection theorem of Dellacherie and Meyer, *Probabilities and Potential*, Sections III.44–45, which needs its own page linked here; and there is a rational time $q$ close to $\tau$ at which a tube has conditional probability zero on a set of positive probability, contradicting conditional full support at $q$. Until these are in place, this page is not ready.

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Lemma 2.9 and its proof in the Appendix.
