# Sort-merge join computes the occurrence join (bag semantics)

Hypotheses: a linear
order on the key type `κ`, and `key` is a join key for the inputs (`hkey`): compatible tuples
of `r` and `s` have equal keys. The inputs need not be sorted. Needs `[Fintype A]` and
`[DecidableEq D]`.
