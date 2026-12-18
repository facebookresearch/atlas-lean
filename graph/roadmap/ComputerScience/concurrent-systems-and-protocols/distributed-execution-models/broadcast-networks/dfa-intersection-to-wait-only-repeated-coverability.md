# From DFA intersection nonemptiness to Wait-Only repeated coverability

The input is a nonempty list of complete deterministic finite automata $A_1,\ldots,A_k$ over the same finite alphabet $\Sigma$, each with exactly one accepting state. Each automaton is given by its states, initial and accepting states and explicit transition table. Write $L(A_i)$ for the words accepted by $A_i$.

There is a polynomial-time many-one reduction that constructs a Wait-Only broadcast protocol with no reception from its initial state and designates a broadcast transition $t$ in it. The output is a positive instance of repeated coverability of $t$ if and only if some word in $\Sigma^*$ belongs to every $L(A_i)$. The word may be empty.

## Depends on

- [Encoded DFA](../../../../TheoryOfComputation/decision-procedures/encoded-finite-automata/encoded-dfa.md)
- [Language of an encoded DFA](../../../../TheoryOfComputation/decision-procedures/encoded-finite-automata/language.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
- [Broadcast protocols and their networks](broadcast-protocols-and-their-networks.md)
- [Repeated coverability of a broadcast transition](repeated-coverability-of-a-broadcast-transition.md)

## Proof depends on

None.

## Expansion

The construction of the control component and the component for each automaton still needs a size bound and both directions of the equivalence, including recovery of a common word from an infinite execution.

## Sources

- Lucie Guillou, Arnaud Sangnier and Nathalie Sznajder, [*Wait-Only Broadcast Protocols Are Easier to Verify*](https://doi.org/10.4230/LIPIcs.MFCS.2025.53), MFCS 2025, LIPIcs 345, §2, pp. 53:3–53:4 (protocols and RepCover), §5, p. 53:16 (lower bound, Figures 7 and 8 and the equivalence before Theorem 5.4).
- The same authors, [*Wait-Only Broadcast Protocols are Easier to Verify*](https://arxiv.org/abs/2506.22144v1), arXiv:2506.22144v1 (2025), §5, pp. 15–16 (automaton restrictions, extension to words and both directions after Theorem 5.4).
