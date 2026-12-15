# Priority queue merge

The strengthened priority-queue conjunction for `List2`, for
`[LinearOrder α]`, carrier `Heap α`, operations `empty`, `insert`, `delMin`,
`getMin`, and `merge`, invariant `invar`, and multiset abstraction
`msetHeap`. It is the conjunction of the following 12 clauses, in this order:

1. `msetHeap (empty : Heap α) = 0`.
2. `∀ ho : Heap α, msetHeap ho = 0 ↔ ho = none`.
3. `∀ (x : α) (ho : Heap α), msetHeap (insert x ho) = {x} + msetHeap ho`.
4. `∀ (ho : Heap α) (x : α), getMin ho = some x →`
   `msetHeap (delMin ho) = msetHeap ho - {x}`.
5. `∀ (ho : Heap α) (x : α), getMin ho = some x → x ∈ msetHeap ho`.
6. `∀ (ho : Heap α) (x y : α), getMin ho = some x → invar ho →`
   `y ∈ msetHeap ho → x ≤ y`.
7. `∀ ho : Heap α, msetHeap ho ≠ 0 → ∃ x, getMin ho = some x`.
8. `invar (empty : Heap α)`.
9. `∀ (x : α) (ho : Heap α), invar ho → invar (insert x ho)`.
10. `∀ ho : Heap α, invar ho → invar (delMin ho)`.
11. `∀ ho1 ho2 : Heap α,`
    `msetHeap (merge ho1 ho2) = msetHeap ho1 + msetHeap ho2`.
12. `∀ ho1 ho2 : Heap α, invar ho1 → invar ho2 → invar (merge ho1 ho2)`.

The scope is exactly as listed: clauses 2, 3, and 11 are unconditional;
clauses 4 and 5 assume only `getMin ho = some x`; clause 7 assumes only
`msetHeap ho ≠ 0`, with no invariant premise; and clause 10 assumes only
`invar ho`, with no nonemptiness premise. Clause 2 mentions `none` directly
rather than `isEmpty`, and clause 3 has the singleton first.

Reference: `Pairing_Heap_List2.thy` in the Archive of Formal Proofs entry
*Pairing Heap*, for the underlying operations and correctness properties.
This exact 12-clause conjunction is the Lean statement: leastness is split
into clauses 5 and 6, several clauses omit invariant or nonemptiness
premises as listed, and clause 7 is derived here and is not a source
clause.
