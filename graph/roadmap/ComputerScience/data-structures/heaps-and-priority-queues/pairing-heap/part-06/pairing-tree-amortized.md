# Pairing Tree Amortized

With `[LinearOrder α]`, the
`AmortizedData (Op α) (BinaryTree α)` value whose data fields are
`arity = arityOp`, `exec = execTree`, `inv = isRoot`,
`cost = costTree`, `Phi = phiTree`, and `U = UTree`. Its proof fields
say that for every `f : Op α` and `ss : List (BinaryTree α)`, if
`∀ s ∈ ss, isRoot s` and `ss.length = arityOp f`, then
`isRoot (execTree f ss)` and
`(costTree f ss : ℝ) + phiTree (execTree f ss) -
(ss.map phiTree).sum ≤ UTree f ss`; they also say that for every
`s : BinaryTree α`, `isRoot s` implies `0 ≤ phiTree s`.
(The `Amortized` interpretation in
`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, with the total fallback values in `execTree`,
`costTree`, and `UTree` as defined in this module.)
