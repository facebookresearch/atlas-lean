# Safety of stateful networks is undecidable under reverting FIFO semantics

A middlebox can forget its state without the network forgetting the packets in transit. Even if every middlebox can reset, no algorithm decides safety for all such networks with ordered channels.

**Input.** Use the topology and ordered steps of [Stateful networks of middleboxes](stateful-networks-of-middleboxes.md). The input is a finite bidirected network of hosts and finite-state middleboxes, together with the initial state of each middlebox. Packets range over a finite set. A host can send any of its allowed packets or consume a packet. Each middlebox transition reads one packet on an input port, changes local state and emits a finite list of packet and output-port pairs, possibly empty. The model allows nondeterminism and self-loops.

**Ordered reverting semantics.** Start in the given local states with every channel empty. Each directed channel is an unbounded FIFO queue: reads remove its first packet and writes append at the tail in output order. In addition to the ordinary host and middlebox steps, there is a separate, optional step for any middlebox $m$: restore $m$ to its given initial state. This step requires no input, leaves every other local state unchanged and preserves every queue exactly. It may occur repeatedly. There is no reordering step.

**Question.** Does some finite run reach a configuration in which at least one middlebox is in its error state? This is the polarity of Definition 4 of Alpernas et al.; safety means a negative answer. Reachability here includes the initial configuration. With no middleboxes the error condition is false.

**Encoding convention.** Number each finite domain from zero. Give the packet count, the list of hosts (each a list of allowed packet indices), the list of middleboxes and the list of directed channels. A middlebox record gives its port and state counts, initial and error state indices and a list of transition rows. Each row gives the old state, input packet and port, new state and ordered list of output pairs (packet, port). A channel gives its source then its destination. Each endpoint is a host index tagged $0$ or a pair of middlebox and port indices tagged $1$, with the tag first. Encode a natural number $n$ by $1^n0$, a list by its length followed by its entries, and a record by its fields in the indicated order. Only well-formed descriptions are instances: every index is in range, no channel joins two hosts, and the reverse of each listed channel is also listed.

**Theorem (Alpernas et al.).** Error reachability under ordered reverting semantics is undecidable. This holds already for the finite-state middleboxes of the paper's Abstract Middlebox Definition Language (AMDL), with state stored in relations over finite domains and an abort action for error. The tables above describe their input and output transitions, not a bound on channel lengths.

## Depends on

- [Stateful networks of middleboxes](stateful-networks-of-middleboxes.md)
- [Relation states and transitions of AMDL middleboxes](amdl-relation-effect-semantics.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../TheoryOfComputation/computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [One perfect FIFO channel simulates a Turing machine](../../concurrent-systems-and-protocols/distributed-execution-models/communicating-finite-state-machines/one-perfect-fifo-channel-simulates-a-turing-machine.md)

## Sources

- K. Alpernas, R. Manevich, A. Panda, M. Sagiv, S. Shenker, S. Shoham and Y. Velner, [*Abstract Interpretation of Stateful Networks*](https://arxiv.org/pdf/1708.05904v3), arXiv:1708.05904v3, §2, pp. 4–6 and Appendix C.1, pp. 25–26 (packets, AMDL and error); §3, pp. 9–11 (network, initial states, FIFO steps and Definition 4); §3.3, pp. 11–12 (separate reset step and Theorem 2(ii)); Appendix B, p. 22 (one-channel simulation and the reset construction). The binary encoding is a convention of this page.
- Proceedings edition of the same paper: *Static Analysis*, SAS 2018, LNCS 11002, Springer, [pp. 86–106](https://doi.org/10.1007/978-3-319-99725-4_8) (not read; unverified).
