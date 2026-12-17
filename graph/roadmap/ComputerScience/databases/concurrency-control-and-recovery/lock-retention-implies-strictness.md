# Termination lock retention implies strictness

Let a finite transaction history with recorded read sources be extended by inserting lock acquisition and release events without changing the order or read sources of its original events. Each acquisition grants one transaction a read or write lock on one item. A lock is held from acquisition until release, or through the end of the sequence if unreleased; no other event drops it or changes its mode. Each read or write occurs while its transaction holds the corresponding read or write lock on the item. Distinct transactions never hold locks on the same item at the same time if at least one of the locks is a write lock. No transaction acquires a lock after it has released a lock or terminated. If a transaction releases any locks, it releases all its held locks at a single event strictly after its commit or abort. Then, whenever a transaction $T_i$ writes an item $x$ and a distinct transaction $T_j$ later reads or writes $x$, the commit or abort of $T_i$ occurs strictly between those two accesses.

## Depends on

- [Finite transaction history with recorded read sources](history-with-recorded-read-sources.md)

## Proof depends on

None.

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, Concurrency Control and Recovery in Database Systems, Addison-Wesley (1987), authors' free edition, Section 3.2, p. 50, Section 3.3, Propositions 3.1–3.2, p. 54, and Section 3.5, Strict 2PL, p. 59, https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter3.pdf
