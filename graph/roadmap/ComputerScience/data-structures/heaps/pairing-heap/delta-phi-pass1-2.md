# Delta Phi pass1

With `[LinearOrder α]`, for every `hs : BinaryTree α`,
`phiTree (pass1 hs) - phiTree hs ≤
2 * Real.logb 2 ((numNodes hs : ℝ) + 1) - (len hs : ℝ) + 2`.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `ΔΦ_pass1`.)
