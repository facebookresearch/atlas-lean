# F Matrix

The **F matrix** of a ranked tree shape (Kim, Rosenberg and Palacios 2020): the
`(n + m - 2) × (n + m - 2)` lower-triangular matrix whose entry `(i, j)`, for `j ≤ i`, is the
number of lineages extant in the interval `j` (counted from the root, from `0`) that persist,
without bifurcating or ending at a sampling event, through the interval `i`
(`LabeledRankedHistory.fMatrix`).
