# Marking equivalence is undecidable for weighted Petri nets

Given two marked Petri nets on the same finite set of indexed places, with arbitrary nonnegative integer input and output weights, it is undecidable whether their reachability sets are equal. The number of places is not fixed. More precisely, no multi-stack machine decides marking equivalence on the binary pair codes, with malformed inputs rejected.

## Depends on

- [Place/transition Petri nets](../../../../place-transition-petri-nets.md)
- [Reachability set and reachability graph](../../../../reachability-set-and-reachability-graph.md)
- [Marking equivalence of Petri nets](marking-equivalence.md)
- [Decidability by multi-stack machines](../../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Inclusion of reachability sets of Petri nets is undecidable](../reachability-set-inclusion-is-undecidable.md) (the linked statement restricts the inputs to ordinary nets; Hack uses only undecidability with arbitrary weights).
- [Reachability set inclusion reduces to marking equivalence](reachability-inclusion-reduces-to-marking-equivalence.md)
- [Decidability transfers along mapping reductions](../../../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Michel Henri Theodore Hack, [*Decidability Questions for Petri Nets*](https://dspace.mit.edu/server/api/core/bitstreams/a55d3a10-0dfc-476c-a56e-282be9357f75/content), MIT PhD thesis, 1976, pp. 23–24 and Definition 2.1 for the weighted convention, §7.1, p. 113, for the problem, and §7.4, Theorem 7.4, p. 124, equality clause. The inclusion premise is Corollary 7.2, p. 121, and the reduction is Theorem 7.3, pp. 122–125.
