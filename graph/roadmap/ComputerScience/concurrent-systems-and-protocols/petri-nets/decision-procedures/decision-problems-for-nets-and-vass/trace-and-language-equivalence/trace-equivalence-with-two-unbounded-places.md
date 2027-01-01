# Trace equivalence is undecidable with at most two unbounded places per net

Consider two ordinary [Petri nets](../../../place-transition-petri-nets.md) with initial markings. All arcs have weight one. Each transition carries one letter of a common alphabet, and different transitions may carry the same letter. A place is *unbounded* if for every natural number $k$ some reachable marking puts more than $k$ tokens there.

The *trace set* of a net consists of the words read along all finite firing sequences from its initial marking, including the empty sequence. There is no restriction on the marking reached.

**Theorem (Jančar).** Even when each net has at most two unbounded places, it is undecidable whether the two trace sets are equal.

## Depends on

- [Place/transition Petri nets](../../../place-transition-petri-nets.md)
- [Reachability set and reachability graph](../../../reachability-set-and-reachability-graph.md)
- [Boundedness and safeness of Petri nets](../../../boundedness-and-safeness.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Expansion

The missing prerequisite is Jančar's semi-simulation of counter machines by Petri nets, including the trace comparison theorem for the resulting pair and the bound on unbounded places in each net.

## Sources

- Javier Esparza and Mogens Nielsen, "Decidability issues for Petri nets: a survey", *Journal of Information Processing and Cybernetics (EIK)* 30(3):143–160, 1994; read as arXiv:2411.01592v1, <https://arxiv.org/abs/2411.01592v1>: Section 2 (labeled nets, trace sets and languages) and Section 4, paragraph "Trace and language equivalences", of arXiv:2411.01592v1, which states all three clauses with their attributions.
