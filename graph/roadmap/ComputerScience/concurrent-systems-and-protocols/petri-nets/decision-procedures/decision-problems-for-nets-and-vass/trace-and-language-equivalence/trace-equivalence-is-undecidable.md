# Trace equivalence of labeled Petri nets is undecidable

Take two ordinary Petri nets with initial markings. All arcs have weight
one. Each transition carries one letter of a common finite alphabet,
and different transitions may carry the same letter. The trace set of
each net consists of the words read along all finite firing sequences
from its initial marking, including the empty sequence.

**Theorem (Hack).** It is undecidable whether the two trace sets are
equal. No total multi-stack machine decides this predicate on the
[trace pair codes](labeled-net-pair-codes.md), rejecting malformed inputs.

## Depends on

- [Pair codes for trace and language equivalence](labeled-net-pair-codes.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Equality of reachability sets of Petri nets is undecidable](../equivalence-language-and-behavioural-properties/marking-equivalence-is-undecidable.md) for ordinary nets
- [Marking equivalence reduces to trace equivalence](marking-equivalence-reduces-to-trace-equivalence.md)
- [Decidability transfers along mapping reductions](../../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Check that the trace reduction preserves both answers on the ordinary
pair codes, including rejection of malformed inputs. The request for
a source verifying Hack's construction remains on the reduction page.

## Sources

The credit below is for the conventions and theorem. The proof by
recording false zero branches is derived here.

- Javier Esparza and Mogens Nielsen, "Decidability issues for Petri nets: a survey", *Journal of Information Processing and Cybernetics (EIK)* 30(3):143–160, 1994; read as arXiv:2411.01592v1, <https://arxiv.org/abs/2411.01592v1>: Section 2 (labeled nets, trace sets and languages) and Section 4, paragraph "Trace and language equivalences", of arXiv:2411.01592v1, which states all three clauses with their attributions.
