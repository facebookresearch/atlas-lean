# Is Row Split

`M'` is a **row split** of the binary matrix `M` along `p` (Hujdurović, Husić, Milanič, Rizzi
and Tomescu 2018, Definition 1.2): every row `M i` of `M` is the bitwise OR of the rows `M' i'`
of `M'` with `p i' = i`, the *split rows* of row `i`; that is, `M i j = true` exactly when
`M' i' j = true` for some split row `i'` of row `i` (for `M'` with finitely many rows,
`isRowSplit_iff_eq_sup` restates this with the supremum in `κ → Bool`). The fibres of `p` play
the role of the source's partition `R_1, …, R_m` of the rows of `M'`. The source assumes that `M`
has no zero row; here the set of split rows of a zero row may be empty, while a nonzero row has
at least one split row (`IsRowSplit.exists_preimage`).
