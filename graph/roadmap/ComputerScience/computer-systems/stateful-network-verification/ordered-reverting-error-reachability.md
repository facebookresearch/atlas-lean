# Error reachability under ordered reverting semantics

A middlebox can forget its state without the network forgetting the packets in transit. The question is whether any middlebox can reach its error state when such resets are allowed but packets stay in FIFO order.

**Input.** Use the topology and ordered steps of [Stateful networks of middleboxes](stateful-networks-of-middleboxes.md). The input is a finite bidirected network of hosts and finite-state middleboxes, together with the initial state of each middlebox. Packets range over a finite set. A host can send any of its allowed packets or consume a packet. Each middlebox transition reads one packet on an input port, updates local state and emits a finite list of packet and output-port pairs, possibly empty. The model allows nondeterminism and self-loops.

**Ordered reverting semantics.** Start in the given local states with every channel empty. Each directed channel is an unbounded FIFO queue. A read removes the head of a chosen incoming queue. After the read, append each output to the unique outgoing queue of its port, in list order, even if the same queue was just read. In addition to the ordinary host and middlebox steps, there is a separate, optional step for any middlebox $m$: restore $m$ to its given initial state. This step requires no input, leaves every other local state unchanged and preserves every queue exactly. It may occur repeatedly. There is no reordering step.

**Question.** Does some finite run reach a configuration in which at least one middlebox is in its error state? This is the polarity of Definition 4 of Alpernas et al.; safety means a negative answer. Reachability here includes the initial configuration. With no middleboxes the error condition is false.

**Encoding convention.** Number each finite domain from zero. Give the packet count, the list of hosts (each a list of allowed packet indices), the list of middleboxes and the list of directed channels. A middlebox record gives its port and state counts, initial and error state indices and a list of transition rows. Each row gives the old state, input packet and port, new state and ordered list of output pairs (packet, port). A channel gives its source then its destination. Each endpoint is a host index tagged $0$ or a pair of middlebox and port indices tagged $1$, with the tag first. Encode a natural number $n$ by $1^n0$, a list by its length followed by its entries, and a record by its fields in the indicated order.

Only well-formed descriptions are instances. All indices must be in range, no channel joins two hosts, and the reverse of each listed channel must also be listed. Each ordered pair of endpoints occurs at most once in the channel list. For each middlebox $m$ and port $c$ used in any output of its table, exactly one listed channel has source $(m,c)$. This last condition concerns destinations, not the number of packets a transition may send to the same port.

## Depends on

- [Stateful networks of middleboxes](stateful-networks-of-middleboxes.md)

## Proof depends on

None.

## Sources

- K. Alpernas, R. Manevich, A. Panda, M. Sagiv, S. Shenker, S. Shoham and Y. Velner, [*Abstract Interpretation of Stateful Networks*](https://arxiv.org/pdf/1708.05904v3), arXiv:1708.05904v3, §2, pp. 4–6 (packets and transitions); §3, pp. 9–11 (channel set, initial states, FIFO steps and Definition 4); §3.3, p. 11 (separate reset step). The binary representation and the unique outgoing channel requirement for used output ports are conventions of this page.
- Proceedings edition of the same paper: *Static Analysis*, SAS 2018, LNCS 11002, Springer, [pp. 86–106](https://doi.org/10.1007/978-3-319-99725-4_8) (not read; unverified).
