# Trace and language equivalence of labeled Petri nets are undecidable

Consider two ordinary [Petri nets](../../../place-transition-petri-nets.md) with initial markings. All arcs have weight one. Each transition carries one letter of a common alphabet, and different transitions may carry the same letter.

The *trace set* of a net consists of the words read along all finite firing sequences from its initial marking, including the empty sequence. Given a final marking, the *language* consists of the words read along those sequences that end at exactly that marking.

**Theorem (Hack).** It is undecidable whether the two nets have equal trace sets (trace equivalence). Given in addition a final marking for each net, it is undecidable whether their languages are equal (language equivalence).

## Depends on

- [Place/transition Petri nets](../../../place-transition-petri-nets.md)
- [Reachability set and reachability graph](../../../reachability-set-and-reachability-graph.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Equality of reachability sets of Petri nets is undecidable](../equivalence-language-and-behavioural-properties/marking-equivalence-is-undecidable.md) (the ordinary net case).

## Expansion

The two missing results are Hack's reductions from marking equivalence to trace equivalence and to language equivalence. Each needs a source proving the correctness of its construction.

## Sources

- Javier Esparza and Mogens Nielsen, "Decidability issues for Petri nets: a survey", *Journal of Information Processing and Cybernetics (EIK)* 30(3):143–160, 1994; read as arXiv:2411.01592v1, <https://arxiv.org/abs/2411.01592v1>: Section 2 (labeled nets, trace sets and languages) and Section 4, paragraph "Trace and language equivalences", of arXiv:2411.01592v1, which states all three clauses with their attributions.
