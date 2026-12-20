# A decreasing channel order prevents deadlock

Let $R$ be a deterministic routing function on a finite strongly connected
interconnection network with channel set $C$. Each channel has a queue of
positive capacity. Use assumptions (i)–(vii) of
[Deadlocked configurations of wormhole networks](deadlocked-configurations-of-wormhole-networks.md).
Consider only legal configurations: every queue respects its
capacity and every flit occupies a channel on a route to its destination.

Suppose there is a strict total order $>$ on $C$ such that $c > c'$ whenever
a message can use channel $c'$ immediately after channel $c$ on its route.
Then $R$ is deadlock free: no such configuration is deadlocked.

## Depends on

- [Channel dependency graph of a routing function](channel-dependency-graph-of-a-routing-function.md)
- [Deadlocked configurations of wormhole networks](deadlocked-configurations-of-wormhole-networks.md)
- [Strict total order](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md)

## Proof depends on

None.

## Sources

- W. J. Dally and C. L. Seitz, [Deadlock-free message routing in multiprocessor interconnection networks](https://authors.library.caltech.edu/records/fd0yr-br438/files/5231-TR-86.pdf), Caltech Computer Science technical report 5231:TR:86 (June 30, 1986), §II, assumptions 1–7 (pp. 2–3), Definitions 1–5 and the explanation of deadlock (pp. 3–4), Theorem 1, second part of the proof on the least channel with a full queue (p. 4), and §III, decreasing channel order (p. 5).
- L. Schwiebert and D. N. Jayasimha, [A necessary and sufficient condition for deadlock-free wormhole routing](https://loren.eng.wayne.edu/papers/jpdc96.pdf), author's manuscript of 2 July 1995, §2 (pp. 2–3) on consecutive channels and §3, Definition 11 (p. 6) on permitted channel use.
