# Garay–Moses fully polynomial Byzantine agreement for n > 3t in t + 1 rounds

In the synchronous model without signatures, binary Byzantine agreement among n > 3t processors can be reached in t + 1 rounds with messages and local computation polynomial in n; for t ≥ 1 this round count is optimal, and an early-stopping variant halts in O(f + 1) rounds when f processors fail.

**Theorem (Garay and Moses, 1998).** Let $n$ processors communicate in synchronous rounds over a complete network of reliable point-to-point links, where the receiver of a message knows its sender and there are no signatures, and let at most $t$ of the processors be faulty, behaving arbitrarily (Byzantine faults). Inputs are binary, $v_i \in \{0, 1\}$. Byzantine agreement requires that every nonfaulty processor decide, that all nonfaulty processors decide the same value, and that if all nonfaulty processors start with the same value $v$ then they decide $v$. If $n > 3t$, there is a deterministic protocol that reaches Byzantine agreement within $t + 1$ rounds in which every message has length, in bits, and every processor performs local computation, bounded by a polynomial in $n$. The source also gives an early-stopping variant in which, in every execution where $f \le t$ processors actually fail, all nonfaulty processors decide within $O(f + 1)$ rounds (and within $t + 1$ rounds in every execution).

For $t \ge 1$ the round bound $t + 1$ is optimal: since $n > 3t \ge t + 2$, the Fischer–Lynch lower bound applies, and every deterministic protocol has an execution in which some nonfaulty processor decides only in round $t + 1$ or later. (For $t = 0$ the lower bound is vacuous; with $n = 1$, for instance, a processor may decide its input immediately.)

## Expansion

The classical exponential-information-gathering protocol of Pease, Shostak and Lamport already reaches agreement in $t + 1$ rounds for $n > 3t$, but its messages relay an information tree whose size grows exponentially in $t$. A formal proof of the polynomial protocol has to define the reduced information each processor keeps and relays, the rule by which a processor that detects inconsistent reports adds the sender to its local set of detected faulty processors and stops using its values, and an invariant over rounds showing that no nonfaulty processor is ever detected and that after round $t + 1$ the decision rule applied to the retained information gives agreement and validity. The polynomial bounds are a separate counting argument on the state and message sizes for binary inputs; the early-stopping variant needs a further argument that, once few faults have occurred, nonfaulty processors detect that their decisions are already fixed.

The optimality clause combines the upper bound with the Fischer–Lynch lower bound, whose hypothesis $n \ge t + 2$ follows from $n > 3t$ when $t \ge 1$; the lower bound is a comparison result and is not used in the proof of the upper bound.

Key unstated prerequisites needed before this node is ready for formalization:

- The synchronous round model with Byzantine faults and its notion of execution, with the agreement and validity conditions for binary inputs.
- Exponential information gathering: the information tree relayed for $t + 1$ rounds and the resolve-by-majority decision rule.
- Fault detection and masking: a processor's local set of processors it has proved faulty, and the invariant that no nonfaulty processor is ever placed in it.
- Polynomial bounds on message length in bits and on local computation, as functions of $n$, for the reduced protocol.
- The Fischer–Lynch $t + 1$ round lower bound for $n \ge t + 2$, for the optimality clause.

## Depends on

- [Synchronous Byzantine agreement protocol](../agreement-protocol.md)
- [Reaching Byzantine agreement](../solves.md)
- [Fischer–Lynch t + 1 round lower bound](fischer-lynch-t-1-round-lower-bound.md)

## Proof depends on

- [Synchronous Byzantine agreement protocol](../agreement-protocol.md)
- [Reaching Byzantine agreement](../solves.md)

## Sources

- Juan A. Garay and Yoram Moses, "Fully Polynomial Byzantine Agreement for n > 3t Processors in t + 1 Rounds", *SIAM Journal on Computing* 27(1), 1998, 247–290, [https://doi.org/10.1137/s0097539794265232](https://doi.org/10.1137/s0097539794265232) (main theorem and early-stopping variant as stated in the abstract; the early-stopping bound is cited only in the form $O(f + 1)$ that the abstract supports).
