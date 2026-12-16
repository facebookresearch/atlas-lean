# Priority queue merge locale

`PriorityQueueMergeSpec` holds for a linearly ordered `α`
on the carrier `BinaryTree α`, with empty tree `BinaryTree.nil`,
emptiness predicate `isEmpty`, operations `merge`, `insert`,
`delMin`, and `getMin`, invariant `fun t => isRoot t ∧ pheap t`, and
abstraction `msetTree`. The specification includes the definedness
clause `∀ q, (isRoot q ∧ pheap q) → msetTree q ≠ 0 →
∃ x, getMin q = some x`. (H. Brinkop and T. Nipkow, "Pairing Heap",
AFP 2016, `Pairing_Heap_Tree.thy`, `pairing: Priority_Queue_Merge`;
the definedness clause is derived here.)
