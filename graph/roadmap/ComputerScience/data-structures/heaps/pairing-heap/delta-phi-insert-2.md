# Delta Phi insert

With `[LinearOrder α]`, for `x : α` and `hp : BinaryTree α`
satisfying `isRoot hp`,
`phiTree (insert x hp) - phiTree hp ≤
Real.logb 2 ((numNodes hp : ℝ) + 1)`.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `ΔΦ_insert`.)
