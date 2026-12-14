# Priority queue merge locale

`List2` satisfies the locale-form specification
`PriorityQueueMergeSpec (empty : Heap α) isEmpty merge insert delMin getMin`
`invar msetHeap`, for `[LinearOrder α]`. Thus the carrier is `Heap α`, the
operations and predicate are `empty`, `isEmpty`, `merge`, `insert`, `delMin`,
and `getMin` in that parameter order, the invariant is `invar`, and the
multiset abstraction is `msetHeap`. The 11 conjuncts are, in order:

1. `msetHeap empty = 0`.
2. `∀ ho : Heap α, invar ho → (isEmpty ho ↔ msetHeap ho = 0)`.
3. `∀ (x : α) (ho : Heap α), invar ho →`
   `msetHeap (insert x ho) = msetHeap ho + {x}`.
4. `∀ (ho : Heap α) (x : α), invar ho → msetHeap ho ≠ 0 →`
   `getMin ho = some x → msetHeap (delMin ho) = msetHeap ho - {x}`.
5. `∀ (ho : Heap α) (x : α), invar ho → msetHeap ho ≠ 0 →`
   `getMin ho = some x → IsLeast {y | y ∈ msetHeap ho} x`.
6. `∀ ho : Heap α, invar ho → msetHeap ho ≠ 0 → ∃ x, getMin ho = some x`.
7. `invar empty`.
8. `∀ (x : α) (ho : Heap α), invar ho → invar (insert x ho)`.
9. `∀ ho : Heap α, invar ho → msetHeap ho ≠ 0 → invar (delMin ho)`.
10. `∀ ho1 ho2 : Heap α, invar ho1 → invar ho2 →`
    `msetHeap (merge ho1 ho2) = msetHeap ho1 + msetHeap ho2`.
11. `∀ ho1 ho2 : Heap α, invar ho1 → invar ho2 → invar (merge ho1 ho2)`.

References: `Pairing_Heap_List2.thy` in the Archive of Formal Proofs entry
*Pairing Heap* for the underlying implementation and correctness, and the
`Priority_Queue_Merge` locale in the Isabelle distribution's
`HOL-Data_Structures/Priority_Queue_Specs.thy` for the form of clauses 1–5
and 7–11. Clause 6 is derived here and is not a clause of that locale.
