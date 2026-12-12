# Priority queue merge book

`PriorityQueueSpec` holds for a linearly ordered `α` on the
carrier `BinaryTree α`, with empty tree `BinaryTree.nil`, operations
`merge`, `insert`, `delMin`, and `getMin`, invariant
`fun t => isRoot t ∧ pheap t`, abstraction `msetTree`, and no
emptiness-predicate argument. The specification includes the
definedness clause `∀ q, (isRoot q ∧ pheap q) → msetTree q ≠ 0 →
∃ x, getMin q = some x`. (T. Nipkow (ed.), *Functional Data
Structures and Algorithms: A Proof Assistant Approach*, ACM Books,
2025, Chapter 14, Figures 14.1–14.2, for the specification apart
from the definedness clause; H. Brinkop and T. Nipkow, "Pairing
Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, for the operations and correctness facts.
The definedness clause is derived here.)
