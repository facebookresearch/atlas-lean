# Constructing the counter-machine view sentence

One multi-stack machine takes a finite two-counter program to the vocabulary, unary conjunctive views with inequalities and first-order sentence given by the successor, uniqueness and step tests. The output tests conditions 1 to 9, with configurations using control labels and with halted steps fixed. This concerns the local conditions on any structure; it does not test whether a halting configuration is reachable from zero.

Use binary numerals encoding strings by a leading one followed by fixed-width character codes. Use delimited lists of instructions with binary register indices and jump targets, and delimited lists of relation declarations, view definitions and a fully parenthesized formula with binary indices for names. Fix distinct character codes for punctuation, digits and operation symbols, and use canonical binary indices. Output zero on malformed input.

## Depends on

- [The unary views encoding a counter-machine run](counter-machine-conditions-in-unary-views.md)
- [First-order queries over unary conjunctive views](first-order-unary-conjunctive-view-queries.md)
- [Conjunctive queries with inequalities](../conjunctive-queries/conjunctive-queries-with-inequalities.md)
- [One step of a counter machine](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/counter-step.md): use two registers and a single halt label for all positions beyond the program.
- [Mapping reductions computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md): the binary input and output convention.

## Proof depends on

- [Unary tests for successors and unique configurations](unary-tests-for-successors-and-unique-configurations.md): correctness of the structural tests.
- [Unary step tests for two counters](unary-step-tests-for-two-counters.md): correctness of the step tests.

## Expansion

Enumerate the labels including the halt label, even for the empty program. Expand all Boolean abbreviations into negation, conjunction and existential quantification, using only unary view atoms.

## Sources

Derived here from the nine local conditions. For the reduction see James Bailey, Guozhu Dong and Anthony Widjaja To, *Logical Queries over Views: Decidability and Expressiveness*, arXiv:0803.2559v1, §5, proof of Theorem 5.1.
