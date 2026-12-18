# Exec Op

With `[LinearOrder α]`, total execution of an `Op α` on a list of
`Heap α` argument states, defined by `execOp .Empty [] = none`,
`execOp (.Insert x) [ho] = insert x ho`,
`execOp .DelMin [ho] = delMin ho`, and
`execOp .Merge [ho1, ho2] = merge ho1 ho2`. Every other
operation/argument-list pair, including `.Empty` on a nonempty list,
`.Insert x` or `.DelMin` on a list of length other than `1`, and
`.Merge` on a list of length other than `2`, gives `none`.
(The specified operation cases are `exec` in
`Pairing_Heap_List2_Analysis.thy`, Archive of Formal Proofs entry
`Amortized Complexity`; the fallback is part of this total Lean
definition.)
