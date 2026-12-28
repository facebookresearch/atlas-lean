# A second wait-die abort on renewed conflict

Under wait-die, distinct transactions have distinct timestamps in a totally ordered set, with
smaller timestamps denoting older transactions. A restart preserves the transaction's timestamp.
Two locks of different transactions conflict when they concern the same item and at least one
is a write lock. When a transaction requests a lock that conflicts with a lock held by another
transaction, wait-die lets the requester wait if its timestamp is smaller than the holder's and
aborts the requester otherwise.

Suppose a younger transaction $T$ is aborted on requesting a lock that conflicts with a lock
held by an older transaction $U$. If, after restarting, $T$ again requests a lock that conflicts
with a lock held by $U$, wait-die aborts $T$ again.

## Depends on

- [Lock mode](../two-phase-locking/lock-mode.md)
- [No starvation under wait-die/wound-wait with retained timestamps (optional liveness)](no-starvation-under-wait-die-wound-wait-with-retained-timest.md)

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, [*Concurrency Control and Recovery in Database Systems*](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter3.pdf#page=40), Addison-Wesley, 1987, §3.2, p. 50 (conflicting locks), and §3.11, pp. 85–87 (timestamp order, the wait-die rule, timestamp retention and renewed conflict).
