# Cell

A potential cell `(i, p)`: the founder `i` followed by the daughter choices `p`, listed from
the most recent division backwards. The founder is `(i, [])` and the daughters of `(i, p)` are
`(i, false :: p)` and `(i, true :: p)`.
