# Wormhole routing deadlock

For deterministic wormhole routing, the cycles that matter are those of the
channel dependency graph, not the interconnection network itself. In Dally
and Seitz's four-node ring, splitting each physical channel into two virtual
channels with separate queues lets the routes follow a decreasing channel
order. The physical ring remains, but the dependency cycle disappears.

- [Channel dependency graph of a routing function](channel-dependency-graph-of-a-routing-function.md)
- [Deadlocked configurations of wormhole networks](deadlocked-configurations-of-wormhole-networks.md)
- [A decreasing channel order prevents deadlock](decreasing-channel-order-prevents-deadlock.md)
- [A channel dependency cycle admits a deadlocked configuration](channel-dependency-cycle-admits-deadlock.md)
- [Dally–Seitz criterion for deadlock freedom](deadlock-freedom-iff-acyclic-channel-dependencies.md)
- [West-first routing is deadlock free](west-first-routing-is-deadlock-free.md)

## Sources

- W. J. Dally and C. L. Seitz, [Deadlock-free message routing in multiprocessor interconnection networks](https://doi.org/10.1109/TC.1987.1676939), *IEEE Transactions on Computers* C-36(5) (1987), §II, Theorem 1, and §III, Fig. 2 (p. 549).
