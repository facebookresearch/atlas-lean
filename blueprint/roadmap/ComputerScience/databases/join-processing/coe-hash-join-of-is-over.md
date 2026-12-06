# Hash join of relations on their common attributes (bag semantics)

If every tuple of
the list `r` is over the schema `S` and every tuple of the list `s` is over the schema `S'`,
then hash join with the key `enc (t.restrict (S ∩ S'))`, for any map `enc` and any
partitioning function `h`, computes the occurrence join. Needs `[Fintype A]`,
`[DecidableEq A]` and `[DecidableEq D]`.
