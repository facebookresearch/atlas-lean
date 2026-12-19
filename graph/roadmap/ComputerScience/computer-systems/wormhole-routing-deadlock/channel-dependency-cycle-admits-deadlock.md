# A channel dependency cycle admits a deadlocked configuration

Let $R$ be a deterministic routing function on a finite strongly connected
interconnection network with positive queue capacities. Use the wormhole
assumptions of [Deadlocked configurations of wormhole networks](deadlocked-configurations-of-wormhole-networks.md),
including the allowance for messages of arbitrary length. Let $D$ be the
channel dependency graph of $R$: its edges record consecutive channels on
message routes.

If $D$ contains a directed cycle, there exists a deadlocked legal configuration
for $R$. The queues respect their capacities and each flit occupies a channel
on a route to its destination. The conclusion concerns existence, not
reachability from empty queues.

## Depends on

- [Channel dependency graph of a routing function](channel-dependency-graph-of-a-routing-function.md)
- [Deadlocked configurations of wormhole networks](deadlocked-configurations-of-wormhole-networks.md)
- [Directed cycle within a vertex list](../../graph-algorithms/traversal-and-connectivity/topological-sorting/directed-cycle-in.md), with all channels in the vertex list.

## Proof depends on

None.

## Sources

- W. J. Dally and C. L. Seitz, [Deadlock-free message routing in multiprocessor interconnection networks](https://authors.library.caltech.edu/records/fd0yr-br438/files/5231-TR-86.pdf), Caltech Computer Science technical report 5231:TR:86 (June 30, 1986), §II, assumptions 1–7 (pp. 2–3), Definitions 1–5 and the explanation of deadlock (pp. 3–4), Theorem 1, first part of the proof on filling the queues of a cycle (p. 4).
- L. Schwiebert and D. N. Jayasimha, [A necessary and sufficient condition for deadlock-free wormhole routing](https://loren.eng.wayne.edu/papers/jpdc96.pdf), author's manuscript of 2 July 1995, §2 (pp. 2–3) on consecutive channels and §3, Definition 11 (p. 6) on permitted channel use.
