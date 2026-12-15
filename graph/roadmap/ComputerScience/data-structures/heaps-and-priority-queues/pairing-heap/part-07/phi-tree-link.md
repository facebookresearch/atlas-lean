# Phi Tree link

With `[LinearOrder α]`, for every `hsx hsy hs : BinaryTree α` and
`x y : α`, with no hypothesis comparing `x` and `y`,
`phiTree (link (.node x hsx (.node y hsy hs))) =
phiTree hsx + phiTree hsy + phiTree hs +
Real.logb 2 (((numNodes hsx + numNodes hsy + 1 : ℕ) : ℝ)) +
Real.logb 2 ((numNodes (.node x hsx (.node y hsy hs)) : ℝ))`.
(Standalone form of an identity in the `ΔΦ_merge` proof in
`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`.)
