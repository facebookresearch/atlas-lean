# Language equivalence of labeled Petri nets is undecidable

Take two ordinary Petri nets, each with an initial and a final marking.
All arcs have weight one. Each transition carries one letter of a common
finite alphabet, and different transitions may carry the same letter.
Each language consists of the words read along finite firing sequences
from the initial marking to exactly the final marking. The empty word
belongs to it exactly when these two markings coincide.

**Theorem (Hack).** It is undecidable whether the two languages are
equal. No total multi-stack machine decides this predicate on the
[language pair codes](labeled-net-pair-codes.md), rejecting malformed inputs.

## Depends on

- [Pair codes for trace and language equivalence](labeled-net-pair-codes.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Trace equivalence of labeled Petri nets is undecidable](trace-equivalence-is-undecidable.md)
- [Encoding traces as languages with an exact final marking](traces-as-exact-final-marking-languages.md)
- [Decidability transfers along mapping reductions](../../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Check both directions of equality transfer through the common word
encoding. The request for a source verifying Hack's reduction from
marking equivalence to language equivalence remains on the encoding page.

## Sources

The credit below is for the conventions and theorem. The proof through
trace equivalence and a common word encoding is derived here.

- Javier Esparza and Mogens Nielsen, "Decidability issues for Petri nets: a survey", *Journal of Information Processing and Cybernetics (EIK)* 30(3):143–160, 1994; read as arXiv:2411.01592v1, <https://arxiv.org/abs/2411.01592v1>: Section 2 (labeled nets, trace sets and languages) and Section 4, paragraph "Trace and language equivalences", of arXiv:2411.01592v1, which states all three clauses with their attributions.
