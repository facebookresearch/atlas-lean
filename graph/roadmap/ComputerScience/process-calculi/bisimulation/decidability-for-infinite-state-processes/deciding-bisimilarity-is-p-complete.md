# Balcázar–Gabarró–Sántha: bisimilarity of finite systems is P-complete

Computing bisimilarity is inherently sequential: the problem is complete for polynomial time, so no fast parallel algorithm exists unless the parallel and sequential classes coincide.

**Theorem (Balcázar, Gabarró and Sántha, 1992).** The problem of deciding, given a finite labelled transition system and two of its states, whether the two states are strongly bisimilar is complete for deterministic polynomial time under logarithmic-space many-one reductions. Membership follows from the partition-refinement algorithm; hardness is proved by reduction from the monotone circuit value problem. Consequently bisimilarity is not in the class of problems solvable in polylogarithmic parallel time with polynomially many processors unless that class equals polynomial time.

## Expansion

A formalization needs the decision problem, logarithmic-space reductions, and the monotone circuit value problem. The reduction builds a transition system whose states are the gates of the circuit, with transitions encoding the gate structure so that a gate state is bisimilar to a fixed true state exactly when the gate evaluates to true.

The correctness proof is an induction on the topological order of the circuit, and the reduction must be shown computable in logarithmic space, which constrains the encoding to be local.

Key unstated prerequisites needed before this node is ready for formalization:

- Logarithmic-space many-one reductions and completeness for polynomial time.
- The monotone circuit value problem as the source of the reduction.
- A local encoding of gates by states whose bisimilarity to a reference state tracks the gate value.

## Depends on

- [Strong bisimilarity implies weak bisimilarity](../to-hom-weak-bisimilarity.md)

## Proof depends on

- [Correctness of naive partition refinement for strong bisimilarity](../../partition-refinement-for-strong-bisimilarity/refine-iter-card-iff-hom-bisimilarity.md)
- [Strong bisimilarity implies weak bisimilarity](../to-hom-weak-bisimilarity.md)
- [Existential abstraction of a labelled transition system](../../existential-abstraction-of-labelled-transition-s/exists-abs.md)

## Sources

- J. L. Balcázar, J. Gabarró and M. Sántha, Deciding bisimilarity is P-complete, Formal Aspects of Computing 4(6A) (1992), 638–648, [https://doi.org/10.1007/bf03180566](https://doi.org/10.1007/bf03180566) (main theorem).
