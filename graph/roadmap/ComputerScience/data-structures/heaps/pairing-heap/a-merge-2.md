# A merge

With `[LinearOrder α]`, for `h1 h2 : BinaryTree α` satisfying
`isRoot h1` and `isRoot h2`,
`(Tmerge h1 h2 : ℝ) + phiTree (merge h1 h2) - phiTree h1 -
phiTree h2 ≤
Real.logb 2 (((numNodes h1 + numNodes h2 + 1 : ℕ) : ℝ)) + 1`.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `A_merge`.)
