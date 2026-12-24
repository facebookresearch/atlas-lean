# Parameterized ring protocols

One process template runs at every position of a ring. In verification the template is given. In synthesis only the predicates and value set are given, and the question is whether a suitable template exists. Ebnenasir gives a synthesis algorithm for nonempty, disjoint conjunctive state predicates: no state of any ring of size $N>1$ satisfies both $R_N$ and $Q_N$. The undecidability result for verification below does not assume disjointness.

- [Symmetric unidirectional ring protocols](symmetric-uni-ring-protocol.md)
- [The leads-to property on symmetric rings](leads-to-property.md)
- [The parameterized leads-to verification problem](parameterized-leads-to-verification.md)
- [Livelock freedom for symmetric unidirectional rings is undecidable](livelock-freedom-undecidable.md)
- [Convergence for symmetric unidirectional rings is undecidable](convergence-undecidable.md)
- [Leads-to verification for symmetric unidirectional rings is undecidable](leads-to-verification-undecidable.md)

The livelock result also has a variant in which exactly one process is enabled at each state of the cycle. This condition restricts the livelock, not just the action table of an individual process.

## Related topics

- [Parameterized verification](../parameterized-verification/README.md)
- [Parameterized model checking of direction-aware token-passing systems is undecidable](../parameterized-verification/parameterized-model-checking-of-token-passing.md)
- [Self-stabilization of Dijkstra's token ring](../../../local-distributed-algorithms/self-stabilization-of-dijkstra-s-k-state-token.md)

## Sources

- Ali Ebnenasir, [*Verification and Synthesis of Symmetric Uni-Rings for Leads-To Properties*](https://theory.stanford.edu/~barrett/fmcad/fmcad2019_proceedings.pdf#page=98), FMCAD 2019, pp. 78–86, Theorem II.11 (the deterministic livelock variant) and Problem III.3, p. 81; Theorem IV.2 and the paragraph following it, p. 82 (disjoint inputs to the synthesis algorithm).
- Ali Ebnenasir, [*Verification and Synthesis of Symmetric Uni-Rings for Leads-To Properties*](https://arxiv.org/pdf/1905.09726v1), arXiv:1905.09726v1 (2019), Theorem 2.12, p. 6 (deterministic livelocks), Problem 3.3, p. 7 and Theorem 4.2, pp. 8–9 (nonempty, disjoint inputs in the paragraph after Figure 3).
