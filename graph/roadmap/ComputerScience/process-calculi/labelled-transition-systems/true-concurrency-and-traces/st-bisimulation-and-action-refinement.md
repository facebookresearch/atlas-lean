# van Glabbeek–Goltz: equivalences preserved by action refinement

Refining an atomic action into a process can separate interleaving-bisimilar systems; recording which actions have started but not finished repairs this, and does so minimally.

**Theorem (van Glabbeek and Goltz, 2001).** Let action refinement replace each action $a$ of a system by a finite nonempty process $r(a)$, applied compositionally to systems with a notion of concurrency. Then strong interleaving bisimilarity is not preserved by refinement: there are interleaving-bisimilar systems whose refinements are not interleaving bisimilar. Define ST-bisimilarity by the bisimulation game on states equipped with the set of currently started but unfinished action occurrences, where transitions are the starts and the terminations of actions. Then ST-bisimilarity is preserved by action refinement, and it is the coarsest equivalence contained in interleaving bisimilarity that is a congruence for refinement; for systems with internal actions the corresponding statement holds for the history-preserving variants.

## Expansion

A formalization needs a model of concurrency with explicit concurrency information (for example event structures or Petri nets), the refinement operation, interleaving bisimilarity and ST-bisimilarity defined by split actions.

The counterexample is explicit and finite. The congruence proof relates an ST-bisimulation on the unrefined systems to a bisimulation on the refined ones, by tracking the state of each started action occurrence; the minimality (coarsest) claim is proved by showing that any congruence for refinement contained in interleaving bisimilarity distinguishes the states that ST-bisimilarity distinguishes.

Key unstated prerequisites needed before this node is ready for formalization:

- A concurrency model supporting action refinement, with the compositional definition of the refinement operation.
- ST-bisimilarity defined via split (start and termination) transitions.
- The counterexample for interleaving bisimilarity and the coarsest-congruence argument for ST-bisimilarity.

## Depends on

- [Strong bisimilarity implies weak bisimilarity](../../bisimulation/to-hom-weak-bisimilarity.md)
- [The Hennessy–Milner theorem](../../hennessy-milner-logic/hennessy-milner-theorem.md)

## Proof depends on

- [Strong bisimilarity implies weak bisimilarity](../../bisimulation/to-hom-weak-bisimilarity.md)
- [The Hennessy–Milner theorem](../../hennessy-milner-logic/hennessy-milner-theorem.md)
- [Existential abstraction of a labelled transition system](../../existential-abstraction-of-labelled-transition-s/exists-abs.md)

## Sources

- R. J. van Glabbeek and U. Goltz, "Refinement of actions and equivalence notions for concurrent systems", Acta Informatica 37(4–5), 2001, 229–327, [https://doi.org/10.1007/s002360000041](https://doi.org/10.1007/s002360000041) (Sections 5–8 — failure of interleaving bisimulation under refinement and the congruence property of ST-bisimulation).
