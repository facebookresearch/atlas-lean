# Priority queue merge book

`PriorityQueueSpec` holds for a linearly ordered `α` on the
carrier `Heap α`, with empty heap `Heap.empty`, operations `merge`,
`insert`, `delMin`, and `getMin`, invariant `pheap`, abstraction
`msetHeap`, and no emptiness-predicate argument. The specification
includes the definedness clause
`∀ q, pheap q → msetHeap q ≠ 0 → ∃ x, getMin q = some x`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms: A
Proof Assistant Approach*, ACM Books, 2025, Chapter 14,
Figures 14.1–14.2, for the specification apart from the definedness
clause; T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, for the operations and correctness facts.
The definedness clause is derived here.)
