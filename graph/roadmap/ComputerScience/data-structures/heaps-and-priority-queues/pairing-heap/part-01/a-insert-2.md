# A insert

With `[LinearOrder α]`, for `x : α` and `h : BinaryTree α`
satisfying `isRoot h`,
`(Tinsert x h : ℝ) + phiTree (insert x h) - phiTree h ≤
Real.logb 2 ((numNodes h : ℝ) + 1)`.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `A_insert`.)
