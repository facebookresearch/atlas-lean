# Ergodicity tested by hits of events of positive measure

Let $(X, \mathcal{F}, \mu)$ be a probability space and $T : X \to X$ a measurable map that preserves $\mu$, that is, $\mu(T^{-1}A) = \mu(A)$ for every $A \in \mathcal{F}$. Call $T$ ergodic if every $A \in \mathcal{F}$ with $T^{-1}A = A$ (an [invariant set](../../birkhoff-ergodic-theorem/is-invariant-set.md)) has $\mu(A) = 0$ or $\mu(A) = 1$. The following are equivalent.

1. $T$ is ergodic.
2. For every $A \in \mathcal{F}$ with $\mu(A) > 0$, the set $\bigcup_{n \ge 1} T^{-n}A$ of points that enter $A$ at some time $n \ge 1$ has measure $1$.
3. For all $A, B \in \mathcal{F}$ with $\mu(A) > 0$ and $\mu(B) > 0$, there is an integer $n \ge 1$ with $\mu(T^{-n}A \cap B) > 0$.

## Depends on

- [Invariant set of a map](../../birkhoff-ergodic-theorem/is-invariant-set.md)
- [Ergodic iff invariants Trivial](../../../not-yet-classified/ergodic-structure/ergodic-iff-invariants-trivial.md)

## Proof depends on

- [Ergodicity tested on almost-invariant events](ergodicity-on-almost-invariant-events.md): the source passes from 1 to 2 through the set $\bigcup_{n \ge 1} T^{-n}A$, which contains its preimage and has the same measure.
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md): gives an $n \ge 1$ with $\mu(T^{-n}A \cap B) > 0$ in 2 ⇒ 3.
- [Invariant set is invariant under every iterate](../../birkhoff-ergodic-theorem/iterate.md): for an invariant set $A$, $T^{-n}A = A$, which gives 3 ⇒ 1.

## Sources

- K. Dajani and S. Dirksin, [*A Simple Introduction to Ergodic Theory*](https://webspace.science.uu.nl/~kraai101/lecturenotes2009.pdf), lecture notes dated December 18, 2008: Definition 1.6.1 and Theorem 1.6.1, (i), (iii) and (iv), p. 20; proof of (i) ⇒ (ii) ⇒ (iii) ⇒ (iv) ⇒ (i), p. 21.
- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=34), course notes, École normale supérieure, §4.1 (definition of ergodicity), p. 27, and exercise E.4.15, p. 34.
