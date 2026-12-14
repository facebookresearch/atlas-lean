# Arge: the buffer tree

Arge introduced the buffer tree, an $(M/B)$-ary search tree whose internal nodes carry buffers flushed lazily in batches, which processes any sequence of $N$ batched dictionary operations in $O(1 + \mathrm{sort}(N))$ I/Os, yielding I/O-optimal external priority queues, sorting, and batched segment trees with output-sensitive reporting.

**Theorem (Arge, 2003).** Work in the external-memory model with an internal memory of $M$ elements and disk blocks of $B$ elements, where $M \ge c B$ for a sufficiently large constant $c$; the cost is the number of block transfers (I/Os) between disk and memory, and elements are moved as indivisible units. For $N \ge 1$ write

$$
\mathrm{sort}(N) = \frac{N}{B} \max\Bigl\{1, \log_{M/B} \frac{N}{B}\Bigr\}.
$$

- *Batched dictionary.* There is a structure, the buffer tree, that starts empty and processes any sequence of $N$ operations, each an insertion or deletion of an element of a totally ordered universe or a membership query whose reply (present or absent at the time of the query) has constant size and may be reported later, in batch, using $O(1 + \mathrm{sort}(N))$ I/Os in total; that is, $O\bigl(\frac{1}{B}\max\{1, \log_{M/B}\frac{N}{B}\}\bigr)$ amortized I/Os per operation, plus an additive constant.
- *Priority queue.* There is an external priority queue for which any sequence of $N$ operations $\mathrm{Insert}$ and $\mathrm{DeleteMin}$, starting from the empty queue, costs $O(1 + \mathrm{sort}(N))$ I/Os.
- *Sorting.* Inserting $N$ elements into a buffer tree and then emptying all buffers reports them in sorted order with $O(1 + \mathrm{sort}(N))$ I/Os.
- *Batched stabbing queries.* The external segment tree built with the same technique processes $N$ operations that insert or delete intervals of the real line, given in advance with their coordinates, and ask for all current intervals containing a query point, reporting all answers, of total size $T$, with $O(1 + \mathrm{sort}(N) + T/B)$ I/Os; the output term is charged separately because replies can be large.

## Expansion

The buffer tree is an $(a, b)$-tree with fan-out $\Theta(M/B)$ and leaves holding $\Theta(B)$ elements, in which each internal node has a buffer of $\Theta(M)$ elements. Operations are collected in blocks of $B$ in memory and appended to the root buffer; when a buffer is full it is emptied by loading it into memory, sorting it and distributing its operations to the children's buffers, at a cost of $O(M/B)$ I/Os per $\Theta(M)$ operations moved one level down; every operation carries a timestamp, its position in the input sequence, and whenever a buffer is sorted the operations on the same element are kept in timestamp order. The invariant is that, for each element, operations in a buffer are newer than all operations on that element in buffers below it and in the leaves, so no operation overtakes an earlier one on the same element. The run of operations on one element in a sorted buffer is replayed in timestamp order: a query whose run contains an earlier update of its element is answered by the latest such update (present after an insertion, absent after a deletion), whatever the incoming state; a query with no earlier update in its run is passed down unanswered, still carrying its timestamp, until it meets an earlier update or reaches the leaf holding the element's current state. Only after the queries of the run have been handled are the run's updates compressed, and then only to the last of them (last write wins), because under set semantics the state after the run depends only on its last update: for the run $\mathrm{Insert}(x), \mathrm{Query}(x), \mathrm{Delete}(x)$ the query is answered present and the run is reduced to $\mathrm{Delete}(x)$, whereas cancelling the insertion against the deletion would wrongly keep $x$ if it was present before the run (an insertion of a present element being a no-op). Each operation thus pays $O(1/B)$ I/Os per level over $O(\max\{1, \log_{M/B}(N/B)\})$ levels, and rebalancing is charged similarly. For sorting with repeated keys, append the input position to each key so that set operations retain every occurrence. The priority queue keeps the smallest elements in memory and empties the buffers on the leftmost path when it needs more.

Key unstated prerequisites needed before this node is ready for formalization:

- The external-memory (I/O) model with indivisible elements, and the sorting bound.
- $(a, b)$-trees and B-trees with fan-out $\Theta(M/B)$.
- Amortized analysis of lazy buffer emptying and of rebalancing.
- Output-sensitive charging for batched range reporting.

## Depends on

- [The external-memory model](the-external-memory-model.md)

## Proof depends on

- [The external-memory model](the-external-memory-model.md)
- [Raw B-trees](../../data-structures/b-trees-skip-lists-and-adaptive-trees/b-tree/btree.md)

## Sources

- L. Arge, “The Buffer Tree: A Technique for Designing Batched External Data Structures”, *Algorithmica* 37(1) (2003), 1–24, [doi:10.1007/s00453-003-1021-x](https://doi.org/10.1007/s00453-003-1021-x) (main theorems on the buffer tree, the external priority queue and the external segment tree).
