# One counted layer of the equality table

Apply one layer to the table `t`,
threading an operation counter: for each entry `v`, compute `s = 1 - ri` (one
subtraction), `a = v * s` and `b = v * ri` (two multiplications), adding `1` to the
counter per operation, so `3` per entry. The list is built in the same order as
`eqTableStep` (via reverse).
