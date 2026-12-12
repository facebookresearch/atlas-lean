# Row split encoding

A matrix `M'` with `m'` rows and `n` columns and a map `p` from its
rows to the `m` rows of the original matrix are stored from cell `base`: cell `base` holds `m'`,
the matrix `M'` follows row by row from cell `base + 1`, and cell `base + 1 + m' n + r` holds
`p r`.
