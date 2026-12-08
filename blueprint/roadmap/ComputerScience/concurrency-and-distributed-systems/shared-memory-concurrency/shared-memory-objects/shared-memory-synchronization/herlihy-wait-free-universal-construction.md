# Herlihy's wait-free universal construction with helping

Every sequential object with a total specification admits a wait-free linearizable implementation for $n$ asynchronous processes using only atomic read/write registers and $n$-process consensus objects.

Let $n \ge 1$ be the number of processes in the [asynchronous shared-memory model](../part-02/the-asynchronous-shared-memory-model.md), and let $T$ be any sequential object type whose specification `apply` is total. Suppose processes share atomic read/write registers and $n$-process wait-free consensus objects (or any object type with [consensus number](../part-01/consensus-number.md) at least $n$).

**Theorem (Herlihy's Wait-Free Universality Theorem, Section 4, Theorem 14).** There exists a linearizable, *wait-free* implementation of $T$ for $n$ processes: every non-faulty process invoking an operation on $T$ completes its own operation in a finite number of its own steps, regardless of the scheduling or crash failures of the other $n - 1$ processes.

Extending [the lock-free universal construction](../part-01/a-lock-free-universal-construction-from.md), Herlihy's construction represents the object as a linked list of cells, each carrying its sequence number `seq`, invocation `inv`, a consensus object `new` holding the post-operation pair `(new.state, new.result)` computed once from the predecessor cell's state, and a consensus object `after` pointing to the next cell in the list, together with an `announce[1..n]` array of single-writer multi-reader registers and a `head[1..n]` array of latest known cells:

1. Process $p$ allocates a cell for its invocation, writes a pointer to that cell into `announce[p]`, and updates `head[p]` to the highest-sequence cell among `head[1..n]`.
2. While its own cell has not yet been threaded into the list (`seq == 0`), process $p$ inspects the process $h = (\mathrm{head}[p].\mathrm{seq} \bmod n) + 1$ in round-robin order: if `announce[h]` points to an unthreaded cell, $p$ proposes `announce[h]` to `head[p].after`; otherwise $p$ proposes its own cell.
3. Once a winning cell is threaded at `head[p].after`, processes agree on its `(new.state, new.result)` via its `new` consensus object (applying the operation once to `head[p].new.state`), set its sequence number to `head[p].seq + 1`, and advance `head[p]`; when $p$'s own cell is threaded, $p$ returns its stored `new.result`.

## Proof sketch

Linearizability follows from the unique total order of cells threaded along the `after` consensus pointers starting from the initial anchor cell: each cell applies its invocation once to the predecessor cell's agreed `new.state` via `new`, preserving the sequential specification and real-time order because a cell is announced before any process can propose it and returns only after being threaded. Wait-freedom holds by Herlihy's Theorem 14: once process $p$ writes its cell to `announce[p]` and scans `head[1..n]`, within at most $n + 1$ cells appended to the list the round-robin index $(\mathrm{seq} \bmod n) + 1$ reaches $p$, at which point every active process that has not yet seen $p$'s cell threaded proposes `announce[p]`, guaranteeing that $p$'s cell is threaded after at most $n + 1$ iterations of the main loop.

## Depends on

- [Linearizability](../part-01/linearizability.md)
- [Consensus number](../part-01/consensus-number.md)
- [Progress conditions for concurrent implementations](../part-01/progress-conditions-for-concurrent.md)
- [A lock-free universal construction from consensus](../part-01/a-lock-free-universal-construction-from.md)

## Proof depends on

- [Linearizability](../part-01/linearizability.md)
- [Consensus number](../part-01/consensus-number.md)
- [A lock-free universal construction from consensus](../part-01/a-lock-free-universal-construction-from.md)

## Sources

- M. Herlihy, "Wait-Free Synchronization", *ACM Transactions on Programming Languages and Systems* 13(1):124–149, 1991, [doi:10.1145/114005.102808](https://doi.org/10.1145/114005.102808), Section 4, Sections 4.1–4.3 and Theorem 14.
