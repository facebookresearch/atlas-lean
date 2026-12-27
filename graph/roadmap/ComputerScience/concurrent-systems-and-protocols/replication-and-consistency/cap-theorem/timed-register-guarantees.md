# Read/write guarantees in a timed execution

Consider a single register with a given initial value. Clients may submit requests at any node. A write supplies a value and calls for an acknowledgement. A read calls for a value.

For the register's history in a timed execution, take the client requests as invocations and the corresponding replies as responses. Use the order of these events in the execution, not the readings of different nodes' clocks. Messages between nodes are not register operations.

- *Availability* means that whenever a non-failing node receives a request, it eventually replies. There is no prescribed deadline for the reply.
- *Atomic consistency* is tested here only on complete histories, those in which every invocation has a response. It means linearizability: the operations must appear to take effect one at a time, each between its invocation and response. Their total order respects real time: if one operation finishes before another starts, the first comes earlier in the order. A read returns the value of the last preceding write in that order, or the initial value if no write precedes it.

## Depends on

- [Gilbert and Lynch's partially synchronous network](gilbert-lynch-partial-synchrony.md)
- [Linearizability](../../shared-memory-objects/linearizability.md)

## Proof depends on

None.

## Sources

- S. Gilbert and N. Lynch, "Brewer's conjecture and the feasibility of consistent, available, partition-tolerant web services", *ACM SIGACT News* 33(2):51–59, 2002, [author's copy](https://www.comp.nus.edu.sg/~gilbert/pubs/BrewersConjecture-SigAct.pdf), §§2.1–2.3, §3.1 (proof of Theorem 1), §§4.1–4.3 and §4.4 (discussion of atomic executions and Definition 3, item 2).
