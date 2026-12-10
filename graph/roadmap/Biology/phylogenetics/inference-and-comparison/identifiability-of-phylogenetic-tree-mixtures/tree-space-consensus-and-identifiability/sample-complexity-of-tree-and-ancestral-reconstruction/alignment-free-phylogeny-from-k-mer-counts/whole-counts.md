# Whole Counts

Whole-sequence overlapping `k`-mer counts at every leaf of an alignment `a` with `m` sites
(`a j i` is the state of leaf `i` at site `j`): for each leaf `i` and word `w` of length `k`, the
number of start positions at which `w` occurs in the sequence of leaf `i`. For `k = 0`, the sole
word is empty and its count is `m + 1`; for `m < k`, all counts are zero.
