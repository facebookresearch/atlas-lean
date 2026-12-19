# Thorup: equivalence between priority queues and sorting

Thorup proved that on a word RAM, priority queues are exactly as hard as sorting: an algorithm sorting $n$ keys in $n \cdot S(n)$ time yields a priority queue with insert and delete-min in $O(S(n))$ time and find-min in constant time.

**Theorem (Thorup, 2007).** On a word RAM with $w$-bit words, let $S(n)$ be a non-decreasing function such that $n$ keys of $w$ bits can be sorted in time $n \cdot S(n)$ using linear space. Then there is a deterministic priority queue for up to $n$ keys of $w$ bits, using linear space, that supports $\mathrm{Insert}$ and $\mathrm{Delete}$ of a given key in $O(S(n))$ time and $\mathrm{FindMin}$ in $O(1)$ time, hence $\mathrm{DeleteMin}$ in $O(S(n))$ time. Conversely, such a priority queue sorts $n$ keys in $O(n \cdot S(n))$ time, so the two problems are equivalent up to constant factors.

## Expansion

The reduction builds a hierarchy of buffers of geometrically increasing sizes, each holding keys in a partially sorted form maintained by calling the sorting algorithm on batches; atomic heaps and exponential search trees of small size handle the top levels in constant time, and keys move down the hierarchy in batches large enough to amortize sorting costs, which are then deamortized. The converse direction is immediate by inserting all keys and repeatedly deleting the minimum.

Key unstated prerequisites needed before this node is ready for formalization:

- The word-RAM model and priority-queue specifications.
- Atomic heaps and constant-time operations on sets of polylogarithmic size.
- Batching and deamortization techniques for multilevel buffer structures.

## Depends on

- [Priority Queue Spec](priority-queue-specification/priority-queue-spec.md)
- [The word-RAM model](../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

- [Priority Queue Spec](priority-queue-specification/priority-queue-spec.md)
- [The word-RAM model](../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Sources

- M. Thorup, “Equivalence between priority queues and sorting”, *Journal of the ACM* 54(6) (2007), 28, [doi:10.1145/1314690.1314692](https://doi.org/10.1145/1314690.1314692) (main theorem, stated in Section 1).
