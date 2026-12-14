# Ergodicity tested on almost-invariant events

Let $(X, \mathcal{F}, \mu)$ be a probability space and $T : X \to X$ a measurable map that preserves $\mu$, that is, $\mu(T^{-1}A) = \mu(A)$ for every $A \in \mathcal{F}$. Call $T$ ergodic if every $A \in \mathcal{F}$ with $T^{-1}A = A$ (an [invariant set](../../birkhoff-ergodic-theorem/is-invariant-set.md)) has $\mu(A) = 0$ or $\mu(A) = 1$. For sets $E, F \subseteq X$ write $E \,\triangle\, F = (E \setminus F) \cup (F \setminus E)$ for their symmetric difference.

Then $T$ is ergodic if and only if every $B \in \mathcal{F}$ with $\mu(T^{-1}B \,\triangle\, B) = 0$ has $\mu(B) = 0$ or $\mu(B) = 1$.

## Remarks

The source defines: "The map $T$ is said to be ergodic if for every measurable set $A$ satisfying $T^{-1}A = A$, we have $\mu(A) = 0$ or $1$." (Definition 1.6.1, p. 20), and states: "Theorem 1.6.1 Let $(X, \mathcal{F}, \mu)$ be a probability space and $T : X \to X$ measure preserving. The following are equivalent: (i) $T$ is ergodic. (ii) If $B \in \mathcal{F}$ with $\mu(T^{-1}B \Delta B) = 0$, then $\mu(B) = 0$ or $1$. […]" (p. 20).

## Depends on

- [Invariant set of a map](../../birkhoff-ergodic-theorem/is-invariant-set.md)
- [Ergodic iff invariants Trivial](../../../not-yet-classified/ergodic-structure/ergodic-iff-invariants-trivial.md)

## Proof depends on

- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md): bounds $\mu(C \,\triangle\, B)$ by $\sum_{k \ge 1} \mu(T^{-k}B \,\triangle\, B)$ in the proof of the forward direction.

## Sources

- K. Dajani and S. Dirksin, [*A Simple Introduction to Ergodic Theory*](https://webspace.science.uu.nl/~kraai101/lecturenotes2009.pdf), lecture notes dated December 18, 2008: Definition 1.2.1 (measure preserving), p. 6; Definition 1.6.1 and Theorem 1.6.1, (i) and (ii), p. 20; proof, p. 21.
