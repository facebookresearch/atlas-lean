# Min Merges

The least number `m` of cycle merges that turn the unbalanced cycles of evenly weighted
genomes `g` and `h` into balanced cycles: `m = n_u - p`, where `n_u` is the number of unbalanced
cycles and `p = maxZeroSumParts g h` (`p ≤ n_u` by `maxZeroSumParts_le_card`). A merge joins two
cycles into one whose imbalance is the sum of theirs, so merges among the unbalanced cycles that
leave only balanced cycles merge the parts of a partition into zero-sum parts, a part of `k`
cycles taking `k - 1` merges and all of them `n_u` minus the number of parts. For weighted
genomes whose total sizes differ, no such merges exist: there is no zero-sum partition, `p = 0`
and the value is `n_u`.
