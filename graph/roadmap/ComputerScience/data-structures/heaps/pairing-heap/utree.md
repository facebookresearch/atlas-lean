# UTree

With `[LinearOrder α]`, the total real-valued per-operation bound
for an `Op α` on a list of `BinaryTree α` argument states, defined by
`UTree .Empty ss = 0` for every `ss`,
`UTree (.Insert x) [h] = Real.logb 2 ((numNodes h : ℝ) + 1)` for
every `x`,
`UTree .DelMin [h] = 2 * Real.logb 2 ((numNodes h : ℝ) + 1) + 4`, and
`UTree .Merge [h1, h2] =
Real.logb 2 (((numNodes h1 + numNodes h2 + 1 : ℕ) : ℝ)) + 1`.
Every other operation/argument-list pair gives `0`.
(The specified operation cases are `U` in
`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`; the fallback is part of this total Lean
definition.)
