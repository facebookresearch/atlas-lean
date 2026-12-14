# Brodal–Lagogiannis–Tarjan: strict Fibonacci heaps

Brodal, Lagogiannis and Tarjan gave strict Fibonacci heaps, the first pointer-based heaps achieving the Fibonacci-heap time bounds in the worst case: constant time for insert, find-min, meld and decrease-key and logarithmic time for delete-min and delete.

**Theorem (Brodal–Lagogiannis–Tarjan, 2012).** There is a comparison-based heap on the pointer machine (using only pointers, with no arrays and no address arithmetic) that supports $\mathrm{MakeHeap}$, $\mathrm{Insert}$, $\mathrm{FindMin}$, $\mathrm{Meld}$ and $\mathrm{DecreaseKey}$ in $O(1)$ worst-case time and $\mathrm{DeleteMin}$ and $\mathrm{Delete}$ in $O(1 + \log n)$ worst-case time, where $n \ge 0$ is the current number of items, using $O(n + 1)$ space; $\mathrm{Delete}$ and $\mathrm{DecreaseKey}$ take a handle to the item, returned by its $\mathrm{Insert}$, and $\mathrm{DecreaseKey}$ requires the new key to be at most the old one.

## Expansion

A strict Fibonacci heap is a single heap-ordered tree whose nodes are active or passive, with active nodes carrying ranks and losses. Invariants bound the total loss, the number of active roots and the degrees of nodes, and active root, loss and root degree reductions restore them. The number of reductions is bounded by a constant on constant-time operations and may be logarithmic on deletion. Meld lazily makes the smaller heap’s nodes passive through a shared flag, but the smaller root key becomes the parent irrespective of heap sizes. The invariants imply that every node of rank $r$ has $\Omega(\varphi^r)$-type size, so ranks are at most logarithmic in $n$; this alone does not bound the length of every chain.

Key unstated prerequisites needed before this node is ready for formalization:

- The pointer machine model and comparison-based heaps.
- Rank and loss invariants and the size bounds they imply (as in the Fibonacci-heap rank analysis).
- Worst-case transformation schedules restoring invariants with constant work per operation, except for deletions, which may take logarithmic work.

## Depends on

- [Priority Queue Merge Spec](priority-queue-specification/priority-queue-merge-spec.md)
- [Pointer machine](../b-trees-skip-lists-and-adaptive-trees/pointer-machine-search-trees/pointer-machine.md)

## Proof depends on

- [Priority Queue Merge Spec](priority-queue-specification/priority-queue-merge-spec.md)
- [Pointer machine](../b-trees-skip-lists-and-adaptive-trees/pointer-machine-search-trees/pointer-machine.md)
- [Rank bound and amortized costs of Fibonacci heaps](fibonacci-heap/rank-bound-and-amortized-costs-of-fibonacci-heaps.md)

## Sources

- G. S. Brodal, G. Lagogiannis and R. E. Tarjan, “Strict Fibonacci heaps”, *Proceedings of the 44th Annual ACM Symposium on Theory of Computing (STOC 2012)* (2012), 1177–1184, [doi:10.1145/2213977.2214082](https://doi.org/10.1145/2213977.2214082) (main theorem, stated in the abstract and Section 1).
