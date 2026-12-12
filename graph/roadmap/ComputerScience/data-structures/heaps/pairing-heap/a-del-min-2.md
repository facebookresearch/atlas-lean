# A del Min

With `[LinearOrder α]`, for `h : BinaryTree α` satisfying
`isRoot h`,
`(TdelMin h : ℝ) + phiTree (delMin h) - phiTree h ≤
2 * Real.logb 2 ((numNodes h : ℝ) + 1) + 4`.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `A_del_min`.)
