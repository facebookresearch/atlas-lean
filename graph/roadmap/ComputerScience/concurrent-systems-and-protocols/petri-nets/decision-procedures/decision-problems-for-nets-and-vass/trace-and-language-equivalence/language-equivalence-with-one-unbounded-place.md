# Language equivalence is undecidable with one unbounded place in one net and none in the other

Consider two ordinary [Petri nets](../../../place-transition-petri-nets.md), each with an initial marking and a final marking. All arcs have weight one. Each transition carries one letter of a common alphabet, and different transitions may carry the same letter. A place is *unbounded* if for every natural number $k$ some reachable marking puts more than $k$ tokens there.

The *language* of a net consists of the words read along finite firing sequences from its initial marking to exactly its final marking, including the empty sequence when these markings coincide.

**Theorem (Valk and Vidal-Naquet).** Even when the first net has exactly one unbounded place and the second has none, it is undecidable whether the two languages are equal.

## Depends on

- [Place/transition Petri nets](../../../place-transition-petri-nets.md)
- [Reachability set and reachability graph](../../../reachability-set-and-reachability-graph.md)
- [Boundedness and safeness of Petri nets](../../../boundedness-and-safeness.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

A source giving the construction of Valk and Vidal-Naquet is needed to identify its proof prerequisites, including the correctness of the language comparison and the separate bounds on unbounded places.

## Sources

- Javier Esparza and Mogens Nielsen, "Decidability issues for Petri nets: a survey", *Journal of Information Processing and Cybernetics (EIK)* 30(3):143–160, 1994; read as arXiv:2411.01592v1, <https://arxiv.org/abs/2411.01592v1>: Section 2 (labeled nets, trace sets and languages) and Section 4, paragraph "Trace and language equivalences", of arXiv:2411.01592v1, which states all three clauses with their attributions.
