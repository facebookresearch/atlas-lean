# Livelock freedom for symmetric unidirectional rings is undecidable

Given a deterministic, self-disabling symmetric unidirectional ring protocol, it is undecidable whether every finite ring of size $N>1$ is free of global livelocks. A global livelock here is an infinite computation cycling back to its starting state: a nonempty sequence of steps from a state to itself repeated indefinitely. The starting state is unrestricted and no fairness condition is imposed.

The input convention here is the binary expansion of a natural number: $M$ ones followed by a zero and the $M^3$ membership bits of the action table in lexicographic order, with one for membership. The domain size $M$ is positive and can vary with the input. Only valid protocol codes are considered.

## Depends on

- [Symmetric unidirectional ring protocols](symmetric-uni-ring-protocol.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

The cited account recalls the undecidability result without giving its reduction. An expansion should state the source problem of that reduction and the correspondence between its instances and the existence of a livelock at some ring size.

## Sources

- Ali Ebnenasir, [*Verification and Synthesis of Symmetric Uni-Rings for Leads-To Properties*](https://theory.stanford.edu/~barrett/fmcad/fmcad2019_proceedings.pdf#page=97), FMCAD 2019, pp. 78–86, §II, p. 80 (global livelock) and the paragraph between Theorems II.10 and II.11, p. 81 (general undecidability, attributed there to Klinkhamer and Ebnenasir).
- Ali Ebnenasir, [*Verification and Synthesis of Symmetric Uni-Rings for Leads-To Properties*](https://arxiv.org/pdf/1905.09726v1), arXiv:1905.09726v1 (2019), §2, p. 4 and Theorem 2.11, p. 6 (general livelocks).
