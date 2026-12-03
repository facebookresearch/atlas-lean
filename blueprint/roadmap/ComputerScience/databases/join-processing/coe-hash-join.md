# Hash join computes the occurrence join (bag semantics), for every partitioning function

**Hash join computes the occurrence join (bag semantics), for every partitioning
function.** Hypothesis: `key` is a join key for the inputs (`hkey`): compatible tuples of `r`
and `s` have equal keys. The number of partitions `m` and the function `h` are arbitrary
(collisions allowed); each compatible pair of input occurrences is emitted in exactly one
partition. Needs `[Fintype A]` and `[DecidableEq D]`.
