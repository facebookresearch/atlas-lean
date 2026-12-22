# Wormhole routing deadlock

For deterministic wormhole routing, the cycles that matter are those of the
channel dependency graph, not the interconnection network itself. In Dally
and Seitz's four-node ring, splitting each physical channel into two virtual
channels with separate queues lets the routes follow a decreasing channel
order. The physical ring remains, but the dependency cycle disappears.

- [Channel dependency graph of a routing function](channel-dependency-graph-of-a-routing-function.md)
- [Deadlocked configurations of wormhole networks](deadlocked-configurations-of-wormhole-networks.md)
- [A decreasing channel order prevents deadlock](decreasing-channel-order-prevents-deadlock.md)
- [Dally–Seitz deadlock-freedom theorem](dally-seitz-deadlock-freedom-theorem.md)
- [West-first routing is deadlock free](west-first-routing-is-deadlock-free.md)

## Sources

- W. J. Dally and C. L. Seitz, [Deadlock-free message routing in multiprocessor interconnection networks](https://authors.library.caltech.edu/records/fd0yr-br438/files/5231-TR-86.pdf), Caltech Computer Science technical report 5231:TR:86 (June 30, 1986), §I, Fig. 1 (p. 1), §II, Theorem 1 (p. 4), and §III, separate queues and the four-node ring before and after splitting, Fig. 2A–B (pp. 4–5).
