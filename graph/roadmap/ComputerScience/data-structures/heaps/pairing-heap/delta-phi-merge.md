# Delta Phi merge

With `[LinearOrder α]`, for `h1 h2 hs1 hs2 : BinaryTree α` and
`x1 x2 : α` satisfying the equation hypotheses
`h1 = .node x1 hs1 .nil` and `h2 = .node x2 hs2 .nil`,
`phiTree (merge h1 h2) - phiTree h1 - phiTree h2 ≤
Real.logb 2 (((numNodes h1 + numNodes h2 : ℕ) : ℝ)) + 1`.
These hypotheses give the two nonempty node shapes; they are not
stated as `isRoot` hypotheses.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `ΔΦ_merge`.)
