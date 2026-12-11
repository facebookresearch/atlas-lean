# Tdel Min

With `[LinearOrder α]`, the natural-number time assigned to
`delMin`, defined by `TdelMin .nil = 0` and
`TdelMin (.node x hs r) = Tpass1 hs + Tpass2 (pass1 hs)` for every
`x`, `hs`, and `r`. There is no `isRoot` hypothesis, no added constant
in the node case, and the right subtree `r` does not occur on the
right-hand side.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `T_del_min`.)
