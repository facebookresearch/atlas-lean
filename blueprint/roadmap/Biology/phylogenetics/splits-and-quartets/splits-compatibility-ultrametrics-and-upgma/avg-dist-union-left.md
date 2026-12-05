# Merging two clusters averages their rows

For disjoint clusters `A` and `B` and any
cluster `C`, the average linkage from `A ∪ B` to `C` is the average of those from `A` and from
`B`, weighted by the sizes of `A` and `B` (both sides are `0` when `A` and `B` are empty). So
replacing the rows of two merged clusters by their size-weighted average gives the rows of their
union.
