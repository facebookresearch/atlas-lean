# Phi Tree pass1 diff

With `[LinearOrder α]`, for every `hs1 hs2 hs : BinaryTree α` and
`x y : α`,
`phiTree (pass1 (.node x hs1 (.node y hs2 hs))) -
phiTree (.node x hs1 (.node y hs2 hs)) =
phiTree (pass1 hs) +
Real.logb 2 (((numNodes hs1 + numNodes hs2 + 1 : ℕ) : ℝ)) -
phiTree hs -
Real.logb 2 (((numNodes hs2 + numNodes hs + 1 : ℕ) : ℝ))`.
(Standalone form of a step in the `ΔΦ_pass1` proof in
`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`.)
