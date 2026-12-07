# Merging two clusters averages their columns

For disjoint clusters `A` and `B` and any
cluster `C`, the average linkage from `C` to `A ∪ B` is the average of those to `A` and to `B`,
weighted by the sizes of `A` and `B` (both sides are `0` when `A` and `B` are empty). So
replacing the columns of two merged clusters by their size-weighted average gives the columns of
their union.
