# Priority queue merge book

`List2` satisfies the nine-property specification with definedness,
`PriorityQueueSpec (empty : Heap α) merge insert delMin getMin invar`
`msetHeap`, for `[LinearOrder α]`. Thus the carrier is `Heap α`, the
operations are `empty`, `merge`, `insert`, `delMin`, and `getMin` in that
parameter order, the invariant is `invar`, and the multiset abstraction is
`msetHeap`. There is no `isEmpty` parameter or clause. The 10 conjuncts are,
in order:

1. `msetHeap empty = 0`.
2. `invar empty`.
3. `∀ (x : α) (ho : Heap α), invar ho →`
   `msetHeap (insert x ho) = msetHeap ho + {x}`.
4. `∀ (x : α) (ho : Heap α), invar ho → invar (insert x ho)`.
5. `∀ (ho : Heap α) (x : α), invar ho → msetHeap ho ≠ 0 →`
   `getMin ho = some x → msetHeap (delMin ho) = msetHeap ho - {x}`.
6. `∀ ho : Heap α, invar ho → msetHeap ho ≠ 0 → invar (delMin ho)`.
7. `∀ (ho : Heap α) (x : α), invar ho → msetHeap ho ≠ 0 →`
   `getMin ho = some x → IsLeast {y | y ∈ msetHeap ho} x`.
8. `∀ ho : Heap α, invar ho → msetHeap ho ≠ 0 → ∃ x, getMin ho = some x`.
9. `∀ ho1 ho2 : Heap α, invar ho1 → invar ho2 →`
   `msetHeap (merge ho1 ho2) = msetHeap ho1 + msetHeap ho2`.
10. `∀ ho1 ho2 : Heap α, invar ho1 → invar ho2 → invar (merge ho1 ho2)`.

References: `Pairing_Heap_List2.thy` in the Archive of Formal Proofs entry
*Pairing Heap* for the underlying implementation and correctness, and
T. Nipkow (ed.), *Functional Data Structures and Algorithms*, ACM Books,
2025, Figures 14.1–14.2, for the form and order of clauses 1–7, 9, and 10.
Clause 8 is derived here, before the merge clauses, and is not one of the
nine properties.
