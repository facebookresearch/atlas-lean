# Repeated coverability for Wait-Only broadcast protocols is PSPACE-hard

Restrict repeated coverability of a broadcast transition to Wait-Only protocols whose initial state has no outgoing reception. The problem is PSPACE-hard: every decision problem in PSPACE admits a polynomial-time many-one reduction to it. The output instance gives the protocol explicitly and designates one of its broadcast transitions.

## Depends on

- [Broadcast protocols and their networks](broadcast-protocols-and-their-networks.md)
- [Repeated coverability of a broadcast transition](repeated-coverability-of-a-broadcast-transition.md)
- [Polynomial space for decision problems](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [Encoded DFA](../../../../TheoryOfComputation/decision-procedures/encoded-finite-automata/encoded-dfa.md)
- [Language of an encoded DFA](../../../../TheoryOfComputation/decision-procedures/encoded-finite-automata/language.md)
- PSPACE-hardness of intersection nonemptiness for a nonempty input list of complete deterministic finite automata over one alphabet, each with exactly one accepting state.
- [From DFA intersection nonemptiness to Wait-Only repeated coverability](dfa-intersection-to-wait-only-repeated-coverability.md)

## Expansion

The source problem still needs its hardness proof with both completeness of the transition tables and the single accepting state restriction. The reduction must preserve the answer in both directions and run in polynomial time in the total size of the list, with the number of automata part of the input.

## Sources

- Lucie Guillou, Arnaud Sangnier and Nathalie Sznajder, [*Wait-Only Broadcast Protocols Are Easier to Verify*](https://doi.org/10.4230/LIPIcs.MFCS.2025.53), MFCS 2025, LIPIcs 345, §2, pp. 53:3–53:4 (Wait-Only restriction, initial state, RepCover and Remark 2.4 on broadcast self-loops), §5, p. 53:16 (lower bound, Figures 7 and 8 and Theorem 5.4).
- The same authors, [*Wait-Only Broadcast Protocols are Easier to Verify*](https://arxiv.org/abs/2506.22144v1), arXiv:2506.22144v1 (2025), §5, pp. 15–16, Theorem 5.4 and the reduction following it.
