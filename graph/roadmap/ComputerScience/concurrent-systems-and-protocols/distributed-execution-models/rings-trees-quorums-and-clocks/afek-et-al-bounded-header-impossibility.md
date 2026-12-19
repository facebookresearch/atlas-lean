# Afek et al.: reliable FIFO communication over lossy reordering channels with finitely many packets exists but is never bounded

A reliable FIFO message layer can be implemented over a channel that loses and reorders, but never duplicates, packets while using only finitely many distinct packets; yet no such implementation is k-bounded for any k: recovery with at most k packets cannot be guaranteed infinitely often along every fair execution.

**Theorem (Afek, Attiya, Fekete, Fischer, Lynch, Mansour, Wang and Zuck, 1994).** A communication layer between a transmitting site $t$ and a receiving site $r$ is given by its message alphabets in the two directions and its set of allowed traces of $\mathrm{send}$ and $\mathrm{recv}$ actions. A *FIFO layer* satisfies, in each direction, no corruption, no prescience (a message is received only after it is sent), no duplication, no loss, no reordering, and progress (a message sent infinitely often is received infinitely often); a *non-duplicating layer* ND satisfies, in each direction, only no corruption, no prescience, no duplication and progress, so that packets may be lost and reordered arbitrarily. A protocol is a pair of I/O automata at $t$ and $r$; the environment may perform $\mathrm{send}$ inputs of FI messages at either site at any time, independently of what has been received (inputs need no feedback), and the composed system $A \parallel ND$ is considered under its fair executions: every automaton task enabled from some point on eventually takes a step, and ND's progress property holds. A protocol solves the reliable message transmission problem (RMTP) for a FIFO layer FI over ND if every trace of every fair execution of the composed system, in each direction, is consistent with FI. Then:

1. if FI has a finite message alphabet, there is a protocol, with no internal actions, that solves RMTP for FI over a non-duplicating layer ND with only finitely many packets: $|M^{tr}_{ND}| = 2|M^{tr}_{FI}| + 3$ and $|M^{rt}_{ND}| = 2|M^{rt}_{FI}| + 3$ suffice;
2. call a solution $(A, ND)$ *$k$-bounded* if every trace of $A \parallel ND$ with infinitely many FI-consistent prefixes has infinitely many FI-consistent prefixes $\alpha$ that are $k$-recoverable, meaning that $\alpha$ can be extended by an ND-consistent sequence in which some FI-message and at most $k$ ND-packets are received. If FI is non-degenerate (has a nonempty message alphabet), then for no $k$ is there a $k$-bounded solution to RMTP for FI over a non-duplicating layer with a finite packet alphabet: in any $k$-bounded solution of a one-way FIFO layer from $t$ to $r$, the packet alphabet of ND from $t$ to $r$ is infinite.

Item 2 is the failure of a uniform recurring recoverability condition: it does not by itself assert that the cost per new message increases steadily along every execution, only that no bound $k$ works infinitely often in all fair traces. Thus the informal conjecture that a reliable layer cannot be built over lossy reordering channels with bounded headers is false as stated, but true for solutions that must recover from faults at bounded cost.

## Expansion

The positive result is modular. Over an *order-preserving* layer, which may lose and duplicate packets but not reorder them, a FIFO layer is implemented by the alternating-bit protocol. An order-preserving layer with a finite alphabet is implemented over a non-duplicating layer by probes: the receiver keeps sending queries and counts how many are unanswered, the transmitter answers each query exactly once with the most recent message it was given, and the receiver outputs a value $m$ once the number of copies of $m$ received since its last output exceeds the number of queries that were unanswered at that output, which guarantees that $m$ was current after that output. Two composition theorems for layer implementations (stacking, and parallel composition of non-interacting layers) combine the parts.

The impossibility rests on two lemmas. First, after any FI-consistent partial trace, the receiver can output a new message only after receiving some packet value more often than copies of it are pending in the channel, since otherwise the pending packets alone could produce the same reception sequence in an execution where the message was never sent. Second, with a finite packet alphabet, the adversary can, in any fair execution, keep in reserve at least $k$ pending copies of every packet value that the transmitter sends infinitely often: it delays (never loses) copies until $k$ of each have accumulated, and it can still deliver every value infinitely often, as progress requires, by delivering only copies sent after the reserve was formed. From then on, receiving at most $k$ packets never exceeds the pending count of any value, so no FI-consistent prefix is $k$-recoverable, contradicting $k$-boundedness. With an infinite alphabet the transmitter can use fresh packet values, which escapes the second lemma.

Key unstated prerequisites needed before this node is ready for formalization:

- Behaviours, traces and the parallel composition and refinement of reactive systems.
- I/O automata, their composition, and the theorem that finite executions are consistent with the component behaviours.
- The six channel axioms (no corruption, no prescience, no duplication, no loss, no reordering, progress) and the FIFO, order-preserving and non-duplicating layer families.
- Composition theorems for layer implementations, and the correctness of the alternating-bit protocol over an order-preserving layer.
- The multiset ordering lemma: an increasing chain in the source's ordering of multisets over a finite alphabet is finite.

## Depends on

- [Message channel semantics](../message-channel-semantics.md)

## Proof depends on

- [Message channel semantics](../message-channel-semantics.md)
- [The alternating-bit protocol transmits data correctly](../../alternating-bit-protocol/abp-data-weakly-bisimilar-buffer.md)

## Sources

- Yehuda Afek, Hagit Attiya, Alan Fekete, Michael Fischer, Nancy Lynch, Yishay Mansour, Dai-Wei Wang and Lenore Zuck, "Reliable communication over unreliable channels", *Journal of the ACM* 41(6), 1994, 1267–1297, [https://doi.org/10.1145/195613.195651](https://doi.org/10.1145/195613.195651) (finite-alphabet solution and nonexistence of bounded solutions).
- Yehuda Afek, Hagit Attiya, Alan Fekete, Michael Fischer, Nancy Lynch, Yishay Mansour, Da-Wei Wang and Lenore Zuck, "Reliable Communication Over Unreliable Channels", MIT Laboratory for Computer Science Technical Memo MIT/LCS/TM-447, October 1992, [https://hdl.handle.net/1721.1/149174](https://hdl.handle.net/1721.1/149174) (Section 3.2 for the axioms and Section 3.3 for the layer families; Theorem 5.7 for the solution; Section 6.1 for k-boundedness; Lemmas 6.1–6.2, Theorem 6.3 and Corollary 6.4 for the impossibility; numbering of this version).
