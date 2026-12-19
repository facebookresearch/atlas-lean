# Sites and failures in atomic commitment

For a distributed transaction, take one process at each site involved in the transaction. The process at the home site, where the transaction originated, is the *coordinator*. The others are *participants*. The coordinator knows the identities of all participants. Each participant knows the coordinator's identity but need not know the other participants' identities.

The network before failures is a connected undirected graph on all sites of the distributed system, with communication links as edges. Processes exchange messages through this network. Each site has a transaction log on stable storage.

- A site either operates correctly or is down. A crash stops computation at that site and erases its volatile state, but preserves the log. The process there fails with the site. On restarting, the site runs recovery before resuming ordinary work. A *total failure* of the transaction's processes means that all their sites are down at the same time.
- A *communication failure* occurs when one operational site cannot communicate with another. In particular, a partition separates the operational sites into groups that can communicate internally but not with one another. A premature timeout also counts as a communication failure.
- Delivered messages arrive intact. An undeliverable message, for example one arriving at a site that is down, is discarded without notifying the sender. The network does not save it for delivery after repair.

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, [*Concurrency Control and Recovery in Database Systems*](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter7.pdf), Addison-Wesley, 1987, §7.1, p. 217; §7.2, pp. 218 to 222; §7.3, pp. 223 to 226.
