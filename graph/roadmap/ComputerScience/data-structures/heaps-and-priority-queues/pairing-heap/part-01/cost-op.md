# Cost Op

With `[LinearOrder α]`, the total natural-number cost of an
`Op α` on a list of `Heap α` argument states, defined by
`costOp .Empty ss = 0` for every `ss`,
`costOp (.Insert x) [ho] = Tinsert x ho`,
`costOp .DelMin [ho] = TdelMin ho`, and
`costOp .Merge [ho1, ho2] = Tmerge ho1 ho2`. Every other
operation/argument-list pair gives `0`.
(The specified operation cases are `cost` in
`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`; the fallback is part of this total Lean
definition.)
