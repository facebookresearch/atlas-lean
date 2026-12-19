# Dally–Seitz criterion for deadlock freedom

Let $R$ be a deterministic routing function on a finite strongly connected
interconnection network. Each channel queue has positive capacity. Use
assumptions (i)–(vii) of
[Deadlocked configurations of wormhole networks](deadlocked-configurations-of-wormhole-networks.md).
Write $D$ for the directed graph on channels in which $c \to c'$ means that
some message route uses $c$ and then immediately $c'$.

**Theorem.** $R$ is deadlock free if and only if $D$ is acyclic.

Here deadlock freedom rules out every nonempty legal configuration in which
each nonempty queue has a head flit that still needs another channel and the
queue of that next channel is full. Legality requires both the capacity
bounds and a route to each flit's destination through its current channel.
There is no requirement that the configuration be reachable from empty queues.

## Depends on

- [Channel dependency graph of a routing function](channel-dependency-graph-of-a-routing-function.md)
- [Deadlocked configurations of wormhole networks](deadlocked-configurations-of-wormhole-networks.md)
- [Acyclic directed graph](../../graph-algorithms/traversal-and-connectivity/topological-sorting/is-acyclic.md)

## Proof depends on

- [Exists topological Order](../../graph-algorithms/traversal-and-connectivity/dag-supported-coefficient-matrices-of-linear-str/exists-topological-order.md)
- [A decreasing channel order prevents deadlock](decreasing-channel-order-prevents-deadlock.md)
- [A channel dependency cycle admits a deadlocked configuration](channel-dependency-cycle-admits-deadlock.md)

## Sources

- W. J. Dally and C. L. Seitz, [Deadlock-free message routing in multiprocessor interconnection networks](https://authors.library.caltech.edu/records/fd0yr-br438/files/5231-TR-86.pdf), Caltech Computer Science technical report 5231:TR:86, §II, assumptions 1–7 (pp. 2–3), Definitions 1–5 and equations (1)–(3) (p. 3), explanation of deadlock and Theorem 1 with both directions of the proof (p. 4). These are printed pages 2–4 (PDF pages 4–6). The title page (PDF page 2) is dated June 30, 1986; the [DOI record](https://doi.org/10.7907/fd0yr-br438) lists 1988 as the publication year. Journal edition: [*IEEE Transactions on Computers* C-36(5) (1987), 547–553](https://doi.org/10.1109/TC.1987.1676939), §II, Definitions 1–5 and Theorem 1 (pp. 548–549).
- L. Schwiebert and D. N. Jayasimha, [A necessary and sufficient condition for deadlock-free wormhole routing](https://loren.eng.wayne.edu/papers/jpdc96.pdf), author's manuscript of 2 July 1995, §2 (pp. 2–3) on the nonadaptive criterion and §3, Definitions 11–12 (pp. 6–7). The linked pages use the queue description in Dally and Seitz with two restrictions. Equation (1) on p. 3 ranges over destinations; here only consecutive channels on a route count. Equation (2) bounds queue sizes; here a flit's route must also permit its channel. Schwiebert and Jayasimha impose permitted occupancy on whole messages, not a separate queue test for individual flits. Journal edition: *Journal of Parallel and Distributed Computing* 32(1) (1996), 103–117, [doi:10.1006/jpdc.1996.0008](https://doi.org/10.1006/jpdc.1996.0008) (not read; unverified).
