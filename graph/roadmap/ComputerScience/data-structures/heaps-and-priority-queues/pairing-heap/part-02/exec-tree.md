# Exec Tree

With `[LinearOrder α]`, total execution of an `Op α` on a list of
`BinaryTree α` argument states, defined by
`execTree .Empty [] = .nil`,
`execTree (.Insert x) [h] = insert x h`,
`execTree .DelMin [h] = delMin h`, and
`execTree .Merge [h1, h2] = merge h1 h2`. Every other
operation/argument-list pair, including `.Empty` on a nonempty list,
`.Insert x` or `.DelMin` on a list of length other than `1`, and
`.Merge` on a list of length other than `2`, gives `.nil`.
(The specified operation cases are `exec` in
`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`; the fallback is part of this total Lean
definition.)
