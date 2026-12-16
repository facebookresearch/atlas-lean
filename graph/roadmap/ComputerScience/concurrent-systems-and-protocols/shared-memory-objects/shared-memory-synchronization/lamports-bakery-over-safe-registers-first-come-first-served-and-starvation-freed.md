# Lamport's bakery over safe registers: first-come-first-served and starvation freedom

Lamport's bakery algorithm remains correct when the single-writer registers $\mathit{choosing}[i]$ and $\mathit{number}[i]$ are merely safe (reads overlapping a write may return any value) and processes may fail and recover: it guarantees mutual exclusion, and it is first-come-first-served, in that a process that completes its doorway before another starts its doorway enters the critical section before the later requester enters, unless the earlier process fails first. Under weak per-process fairness and a finite bound on the number of failures, every trying process that does not fail eventually enters the critical section.

## Proof sketch

If the earlier process is still waiting with its ticket fixed when the later process chooses a ticket, the later process takes a larger ticket. It cannot enter while the earlier process is still waiting without having entered or failed. Once failures stop, tickets of processes behind a waiting process increase, so the waiting process eventually holds the minimum (ticket, identifier) pair among those trying.

## Depends on

- [Lamport's order on (ticket, name) pairs](../../bakery-algorithm/before.md)
- [Weakly Fair](../../distributed-execution-models/weakly-fair.md)

## Sources

- Leslie Lamport, A New Solution of Dijkstra's Concurrent Programming Problem, Communications of the ACM 17(8) (1974), pp. 453–455, especially pp. 454–455, Assertions 1–3.
