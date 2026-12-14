# Mellor-Crummey–Scott queue lock: FIFO mutual exclusion with local spinning and O(1) remote references

The MCS list-based queue lock, built from fetch-and-store and compare-and-swap, grants a lock in first-in first-out order, lets every waiting processor spin only on its own locally accessible flag, and needs $O(1)$ remote references per acquisition.

**Theorem (Mellor-Crummey and Scott, 1991).** Memory is sequentially consistent: reads, writes, fetch-and-store and compare-and-swap on shared locations are atomic and take effect in a single total order consistent with each processor's program order (no claim is made for implementations with data races under a weaker language-level memory model). Processors do not fail, every critical section terminates, and scheduling is fair: every processor that is not halted takes infinitely many steps. A lock is a shared pointer $L$ to a queue node, initially nil; each processor that uses the lock owns a queue node $I$, used by at most one acquisition of that lock at a time and not reused before the corresponding release has completed, with fields $\mathit{next}$ (a pointer) and $\mathit{locked}$ (a Boolean), allocated in shared memory locally accessible to that processor. To acquire, a processor sets $I.\mathit{next} := \mathrm{nil}$, atomically swaps $I$ into $L$ by fetch-and-store, obtaining the previous tail $\mathit{pred}$; if $\mathit{pred} \ne \mathrm{nil}$ it sets $I.\mathit{locked} := \mathrm{true}$, links $\mathit{pred}.\mathit{next} := I$, and spins while $I.\mathit{locked}$. To release, if $I.\mathit{next} = \mathrm{nil}$ it attempts compare-and-swap$(L, I, \mathrm{nil})$ and returns if it succeeds; otherwise it spins while $I.\mathit{next} = \mathrm{nil}$; finally it sets $I.\mathit{next}.\mathit{locked} := \mathrm{false}$. This lock

1. guarantees mutual exclusion and grants the lock in first-in first-out order, namely the order of the processors' fetch-and-store operations on $L$; under the fairness and no-failure assumptions, every processor that has swapped its node into $L$ eventually completes its link $\mathit{pred}.\mathit{next} := I$, every lock holder eventually releases, and hence no processor starves;
2. lets each processor spin only on fields of its own queue node, which are locally accessible;
3. uses a constant amount of space per lock (one pointer) plus one queue node per contending processor;
4. requires only $O(1)$ remote memory references (network transactions) per lock acquisition, independently of the number of processors attempting to acquire the lock, both on cache-coherent machines and on machines with physically distributed shared memory and no coherent caches.

Without compare-and-swap, a variant of the release operation that uses only fetch-and-store keeps properties 2–4 but loses the guarantee of first-in first-out order.

## Expansion

The queue of waiting processors has two parts: the list obtained by following $\mathit{next}$ pointers from the lock holder's node, and, at any moment, possibly several *pending links*, nodes that have been swapped into $L$ by fetch-and-store but whose owner has not yet written $\mathit{pred}.\mathit{next} := I$; such a node is the tail (or lies after the tail of the linked part) but is not reachable by following $\mathit{next}$ pointers. The invariant relates $L$, the $\mathit{next}$ links, the pending links and the $\mathit{locked}$ flags to an abstract FIFO queue ordered by the fetch-and-store operations. Fetch-and-store appends atomically, so the order of appends is the order of service. A processor that finds a predecessor spins on its own $\mathit{locked}$ flag until the predecessor clears it during release, and the release-side spin on $I.\mathit{next}$ covers a pending link of the successor: without the fairness assumption the successor could be paused forever between its swap and its link, and the releaser would wait forever. Compare-and-swap on $L$ lets a processor with no visible successor determine, in one atomic step, that it is the last in the queue and remove itself.

Key unstated prerequisites needed before this node is ready for formalization:

- An asynchronous shared-memory model with atomic fetch-and-store and compare-and-swap on pointers
- Remote-memory-reference cost models for cache-coherent and distributed shared-memory machines
- A queue invariant linking the tail pointer, the next links and the locked flags, from which mutual exclusion and first-in first-out order follow

## Depends on

- [The asynchronous shared-memory model](../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](../shared-memory-objects/progress-conditions-for-concurrent.md)
- [The mutual exclusion problem](the-mutual-exclusion-problem.md)

## Proof depends on

- [The asynchronous shared-memory model](../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](../shared-memory-objects/progress-conditions-for-concurrent.md)
- [The mutual exclusion problem](the-mutual-exclusion-problem.md)

## Sources

- John M. Mellor-Crummey and Michael L. Scott, "Algorithms for scalable synchronization on shared-memory multiprocessors", *ACM Transactions on Computer Systems* 9(1), 1991, pp. 21–65, [https://doi.org/10.1145/103727.103729](https://doi.org/10.1145/103727.103729) (Section 2.4, Figures 5 and 7).
