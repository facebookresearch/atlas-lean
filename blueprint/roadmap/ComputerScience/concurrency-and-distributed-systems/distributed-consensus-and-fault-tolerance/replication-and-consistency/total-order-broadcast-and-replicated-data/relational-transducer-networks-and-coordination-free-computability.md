# Relational transducer networks and coordination-free computability

A relational transducer network executes a common declarative database program asynchronously across a finite connected undirected network over a horizontally partitioned input, formalizing eventual consistency and coordination-free distributed querying.

Following Ameloot, Neven, and Van den Bussche, fix a finite relational input schema $\mathcal{S}_{\mathrm{in}}$, system schema $\mathcal{S}_{\mathrm{sys}} = \{\mathrm{Id}, \mathrm{All}\}$, message schema $\mathcal{S}_{\mathrm{msg}}$, memory schema $\mathcal{S}_{\mathrm{mem}}$, and output arity $k \ge 0$.

- **Network and horizontal partitioning.** A *network* is a finite, connected, *undirected* graph $\mathcal{N} = (V, E)$ with $V \subset \mathbf{dom}$. A *horizontal partition* $H$ of a finite input instance $I$ over $\mathcal{N}$ assigns each node $v \in V$ a local input sub-instance $H(v) \subseteq I$ such that $\bigcup_{v \in V} H(v) = I$.
- **Relational transducer.** An *abstract relational transducer* $\Pi$ (parameterized by a local query language $\mathcal{L}$, such as FO or nonrecursive Datalog) specifies deterministic transition queries over the combined input, system, message, and memory schema that on each local step update memory relations, send facts to the message buffers of neighbors in $\mathcal{N}$, and append (inflationarily, without retraction) $k$-ary output tuples. System relation $\mathrm{Id}$ stores $\{v\}$ at node $v$, and $\mathrm{All}$ stores $V$. A transducer is *oblivious* if it uses neither $\mathrm{Id}$ nor $\mathrm{All}$.
- **Fair runs, consistency, and distributed computation.** Nodes transition asynchronously either by receiving one fact from their incoming multiset buffer (messages may be arbitrarily delayed or reordered, without loss or duplication) or by a *heartbeat* transition reading no message. A *fair run* performs infinitely many heartbeats at every node and eventually delivers every sent message; its output is the union of all output tuples emitted across $V$. A transducer $\Pi$ *distributedly computes* a query $Q$ if it is consistent and network-topology independent: for every finite connected network $\mathcal{N}$, every input $I$, every horizontal partition $H$ of $I$ on $\mathcal{N}$, and every fair run of $(\mathcal{N}, \Pi)$ on $H$, the run's output equals $Q(I)$.
- **Coordination-freeness.** A network-topology independent transducer $\Pi$ is *coordination-free* if for every finite connected network $\mathcal{N}$ and every input instance $I$, there exists a horizontal partition $H$ of $I$ on $\mathcal{N}$ and a run of $(\mathcal{N}, \Pi)$ on $H$ that reaches a quiescence point (already emitting the complete output $Q(I)$) using *only heartbeat transitions*—i.e., without receiving any inter-node messages.

## Depends on

- [Asynchronous message-passing systems](../../distributed-execution-models/part-01/asynchronous-message-passing-systems.md)
- [Weak and strong fairness](../../distributed-execution-models/part-02/weak-and-strong-fairness.md)

## Proof depends on

- [Asynchronous message-passing systems](../../distributed-execution-models/part-01/asynchronous-message-passing-systems.md)
- [Weak and strong fairness](../../distributed-execution-models/part-02/weak-and-strong-fairness.md)

## Sources

- T. J. Ameloot, F. Neven and J. Van den Bussche, "Relational Transducers for Declarative Networking", *Journal of the ACM* 60(2):Article 15, 2013, [doi:10.1145/2450142.2450151](https://doi.org/10.1145/2450142.2450151), Sections 2, 3, and 5 (extended abstract [arXiv:1012.2858](https://arxiv.org/abs/1012.2858), Sections 2.1, 3, and 5).
- J. M. Hellerstein and P. Alvaro, "Keeping CALM: When Distributed Consistency Is Easy", *Communications of the ACM* 63(9):72–81, 2020, [doi:10.1145/3369736](https://doi.org/10.1145/3369736), Section "The CALM Theorem".
