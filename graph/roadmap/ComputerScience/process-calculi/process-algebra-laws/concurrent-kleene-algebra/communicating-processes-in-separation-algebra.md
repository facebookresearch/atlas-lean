# Communicating processes in separation algebra

*Tracelet separation models* interpret communicating processes as sets of finite event graphs (tracelets) equipped with disjoint event composition and causal dependency arrows, giving a concrete model of both separation algebra and concurrent Kleene algebra.

Let $E$ be a universe of event occurrences carrying action labels (internal actions, channel sends, channel receives, or memory reads/writes) and let a *tracelet* be a pair $(X, \prec)$ consisting of a finite event set $X \subseteq E$ and an acyclic causal relation $\prec \subseteq X \times X$. Two tracelets $(X_1, \prec_1)$ and $(X_2, \prec_2)$ are *disjoint* ($X_1 \cap X_2 = \emptyset$) when they share no event occurrences; their parallel composition is $(X_1 \cup X_2, \prec_1 \cup \prec_2)$ (or with permitted cross-channel synchronization edges), and their sequential composition adds causal dependencies forbidding events of $X_2$ from preceding events of $X_1$.

Lifting tracelet composition pointwise to sets of tracelets yields a complete concurrent Kleene algebra (concurrent quantale) in which process parallel composition, message-passing ownership transfer, and spatial separating conjunction share the same underlying disjointness relation.

## Depends on

- [Concurrent Kleene algebra](concurrent-kleene-algebra.md)
- [Separation algebras](../../../program-logics-and-verification/separation-logic-metatheory/abstract-separation-logic/separation-algebras.md)

## Proof depends on

None.

## Sources

- C. A. R. Hoare, B. Möller, G. Struth and I. Wehrman, "Concurrent Kleene Algebra and its Foundations", *Journal of Logic and Algebraic Programming* 80(6), 2011, pp. 266–296, [DOI 10.1016/j.jlap.2011.04.005](https://doi.org/10.1016/j.jlap.2011.04.005), Section 7.
