# Priority queue merge locale

`PriorityQueueMergeSpec` holds for a linearly ordered `α`
on the carrier `Heap α`, with empty heap `Heap.empty`, emptiness
predicate `isEmpty`, operations `merge`, `insert`, `delMin`, and
`getMin`, invariant `pheap`, and abstraction `msetHeap`. The
specification includes the definedness clause
`∀ q, pheap q → msetHeap q ≠ 0 → ∃ x, getMin q = some x`.
(T. Nipkow, "Pairing Heap", AFP 2016, `Pairing_Heap_List1.thy`,
`pairing: Priority_Queue_Merge`; the definedness clause is derived
here.)
