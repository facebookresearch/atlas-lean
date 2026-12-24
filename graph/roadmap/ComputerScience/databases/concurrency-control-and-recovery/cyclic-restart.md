# Cyclic restart in priority-based deadlock prevention

A request conflicts with a lock held by another transaction if both concern the same item and
at least one is a write lock. Each attempt of a transaction carries a priority, assigned to it
by the system when the attempt begins. A priority-based scheduler compares the requester with the holder.
It lets the requester wait if its priority is higher than the holder's and aborts it otherwise.

A transaction suffers **cyclic restart** (or **livelock**) when it keeps executing new attempts
but never completes: on each attempt it is aborted at a lock request because its priority is too
low to wait, and then restarts.

## Depends on

- [Lock mode](../two-phase-locking/lock-mode.md)

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, [*Concurrency Control and Recovery in Database Systems*](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter3.pdf#page=38), Addison-Wesley, 1987, §3.2, p. 50 (conflicting locks), and §3.11, pp. 84–85 (priority comparison and cyclic restart).
