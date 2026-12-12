# F Matrix

The F matrix of a ranked labeled history of `n` genes, of size `n - 1`, from its ancestral
partitions: for `j ≤ i`, entry `(i, j)` is the number of blocks common to the partitions with
`j + 2` and `i + 2` blocks, that is, the number of the `j + 2` lineages of the interval `j`
(counted from the root, from `0`) that do not bifurcate through the interval `i`.
