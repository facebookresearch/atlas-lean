# Tpass2

The natural-number time assigned to `pass2`, defined by
`Tpass2 (.node x l hs) = Tpass2 hs + 1` for every `x`, `l`, and `hs`,
and `Tpass2 .nil = 1`. The recursion is on the right subtree `hs`.
This definition takes no `LinearOrder α` argument.
(`Pairing_Heap_Tree_Analysis2.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `T_pass2`.)
