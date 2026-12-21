# UOp

With `[LinearOrder α]`, the total real-valued per-operation bound
for an `Op α` on a list of `Heap α` argument states, defined by
`UOp .Empty ss = 0` for every `ss`,
`UOp (.Insert x) [ho] = Real.logb 2 ((szHeap ho : ℝ) + 1)` for every
`x`, `UOp .DelMin [ho] = 2 * Real.logb 2 ((szHeap ho : ℝ) + 1) + 4`,
and `UOp .Merge [ho1, ho2] =
2 * Real.logb 2 ((szHeap ho1 : ℝ) + (szHeap ho2 : ℝ) + 1)`.
Every other operation/argument-list pair gives `0`.
(The specified operation cases are `U` in
`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`; the fallback is part of this total Lean
definition.)
