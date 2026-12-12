# F Matrix

The F matrix of a labeled ranked history, of size `n + m - 2`: for `j ≤ i`, entry `(i, j)`
is the number of lineages extant in the interval `j` (counted from the root, from `0`) that
persist, without bifurcating or ending at a sampling event, through the interval `i`; entries
above the diagonal are zero. In the source's notation, indexed from `1`, this entry is
`F_{i+1, j+1}`.
