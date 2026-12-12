# Delta Phi del Min

With `[LinearOrder α]`, for every `hs : BinaryTree α` and `x : α`,
`phiTree (delMin (.node x hs .nil)) - phiTree (.node x hs .nil) ≤
2 * Real.logb 2 ((numNodes hs : ℝ) + 1) - (len hs : ℝ) + 2`.
The bound is in terms of the left subtree `hs`; the right subtree in
the statement is `.nil`.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `ΔΦ_del_min`.)
