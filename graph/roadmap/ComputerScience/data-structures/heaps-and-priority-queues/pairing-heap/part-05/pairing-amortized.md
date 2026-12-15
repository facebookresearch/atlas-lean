# Pairing Amortized

With `[LinearOrder α]`, the `AmortizedData (Op α) (Heap α)` value
whose data fields are `arity = arityOp`, `exec = execOp`,
`inv = fun _ => True`, `cost = costOp`, `Phi = phiHeap`, and
`U = UOp`. Its proof fields say that for every `f : Op α` and
`ss : List (Heap α)`, if `∀ s ∈ ss, True` and
`ss.length = arityOp f`, then the executed state satisfies `True` and
`(costOp f ss : ℝ) + phiHeap (execOp f ss) - (ss.map phiHeap).sum ≤
UOp f ss`; they also say that for every `s : Heap α`, `True` implies
`0 ≤ phiHeap s`.
(The `Amortized` interpretation in
`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, with the total fallback values in `execOp`,
`costOp`, and `UOp` as defined in this module.)
