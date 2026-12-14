# Amortized

With `[LinearOrder α]`, the conjunction of the following three
statements, in this order:
`∀ (f : Op α) (ss : List (Heap α)), (∀ s ∈ ss, True) →
ss.length = arityOp f → True`;
`∀ s : Heap α, True → 0 ≤ phiHeap s`; and
`∀ (f : Op α) (ss : List (Heap α)), (∀ s ∈ ss, True) →
ss.length = arityOp f → (costOp f ss : ℝ) + phiHeap (execOp f ss) -
(ss.map phiHeap).sum ≤ UOp f ss`.
(The obligations of the `Amortized` interpretation in
`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`; this explicit conjunction is the Lean
packaging.)
