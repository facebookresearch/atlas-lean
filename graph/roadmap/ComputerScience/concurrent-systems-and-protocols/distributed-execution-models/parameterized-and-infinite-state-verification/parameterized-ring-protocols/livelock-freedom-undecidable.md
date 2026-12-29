# Livelock freedom for symmetric unidirectional rings is undecidable

Given a deterministic, self-disabling symmetric unidirectional ring protocol, it is undecidable whether every finite ring of size $N>1$ is free of global livelocks. A global livelock here is an infinite computation cycling back to its starting state: a nonempty sequence of steps from a state to itself repeated indefinitely. The starting state is unrestricted and no fairness condition is imposed.

The input convention here is the binary expansion of a natural number: $M$ ones followed by a zero and the $M^3$ membership bits of the action table in lexicographic order, with one for membership. The domain size $M$ is positive and can vary with the input. Only valid protocol codes are considered.

## Depends on

- [Symmetric unidirectional ring protocols](symmetric-uni-ring-protocol.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Wang tiles and valid tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Expansion

Klinkhamer reduces the periodic domino problem for NW-deterministic Wang tiles to livelock detection. The constructed protocol has a livelock at some ring size exactly when the tiles admit a periodic tiling. Livelock freedom is the complementary question. An expansion should cover the periodic problem, the conversion to action tiles and the correspondence between periodic tilings and livelocks.

## Sources

- Alex Peter Klinkhamer, [*On the Limits and Practice of Automatically Designing Self-Stabilization*](https://pages.mtu.edu/~aebnenas/files/apk-diss.pdf#page=115), PhD dissertation, Michigan Technological University, 2016, Theorem 7.4.1 and the opening of §7.4.1, pp. 97–98 (detection and its complement); pp. 85–87 (process model), Problem 7.3.2 and Lemmas 7.3.3 and 7.3.6, pp. 91–93, 96–97 (periodic tiling reduction).
- Ali Ebnenasir, [*Verification and Synthesis of Symmetric Uni-Rings for Leads-To Properties*](https://theory.stanford.edu/~barrett/fmcad/fmcad2019_proceedings.pdf#page=97), FMCAD 2019, pp. 78–86, §II, p. 80 (global livelock) and the paragraph between Theorems II.10 and II.11, p. 81 (general undecidability, attributed there to Klinkhamer and Ebnenasir).
- Ali Ebnenasir, [*Verification and Synthesis of Symmetric Uni-Rings for Leads-To Properties*](https://arxiv.org/pdf/1905.09726v1), arXiv:1905.09726v1 (2019), §2, p. 4 and Theorem 2.11, p. 6 (general livelocks).
