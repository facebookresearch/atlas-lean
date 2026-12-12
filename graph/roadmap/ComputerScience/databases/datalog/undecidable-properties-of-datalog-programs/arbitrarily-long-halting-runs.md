# Undecidability of arbitrarily long halting runs

No algorithm decides, given a nondeterministic Turing machine with a single tape semi-infinite to the right, whether its runs from the empty tape to the halting state can have arbitrarily large finite length.

## Proof sketch

Appendix C.1 starts from the halting problem. For each transition into $\mathrm{HALT}$, the authors retain that transition and add an alternative that idles in the same state on the same scanned symbol without moving the head. A run about to halt can take this alternative arbitrarily many times and then halt.

## Depends on

- [The long-halting-run property](long-halting-run-property.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

The source starts with empty-tape halting. An implementation using the linked halting theorem for codes and inputs must also supply the passage to the single-tape, empty-input machine convention; the two problems are not the same statement.

## Sources

- Filip Mazowiecki, Joanna Ochremiak and Adam Witkowski, [*Eliminating Recursion from Monadic Datalog Programs on Trees*](https://doi.org/10.1007/978-3-662-48057-1_31), MFCS 2015, pp. 394–406. [Extended version, arXiv:1505.02444v1](https://arxiv.org/abs/1505.02444v1), Appendix C.1, opening two paragraphs of the proof of Theorem 11.
