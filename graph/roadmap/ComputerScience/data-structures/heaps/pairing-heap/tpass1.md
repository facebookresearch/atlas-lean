# Tpass1

The natural-number time assigned to `pass1`, defined by
`Tpass1 (.node x l (.node y m hs)) = Tpass1 hs + 1` for every `x`, `l`,
`y`, `m`, and `hs`, and `Tpass1 t = 1` in the remaining cases
`t = .nil` and `t = .node x l .nil`. The recursion is on `hs`, the
right subtree of the second node. This definition takes no
`LinearOrder α` argument.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `T_pass1`.)
