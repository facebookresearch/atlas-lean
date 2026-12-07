# Slot Ways

Count placements of `a` marks among two ancestral slots that yield `i` marked daughter tips.
If both lineages survive, this is `choose 2 a` when `i = a` and zero otherwise. If they coalesce,
both tips inherit the first slot: the count is `choose 1 a` for `i = 0`, `choose 1 (a−1)` for `i =
2` and `a > 0`, and zero otherwise.
