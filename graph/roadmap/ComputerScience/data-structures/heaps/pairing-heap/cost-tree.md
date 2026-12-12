# Cost Tree

With `[LinearOrder α]`, the total natural-number cost of an
`Op α` on a list of `BinaryTree α` argument states, defined by
`costTree .Empty ss = 0` for every `ss`,
`costTree (.Insert x) [h] = Tinsert x h`,
`costTree .DelMin [h] = TdelMin h`, and
`costTree .Merge [h1, h2] = Tmerge h1 h2`. Every other
operation/argument-list pair gives `0`.
(The specified operation cases are `cost` in
`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`; the fallback is part of this total Lean
definition.)
