# Merge join computes the occurrence join (bag semantics)

Hypotheses: a linear order on
the key type `κ`; both inputs sorted by `key` (`hr`, `hs`, as `List.Pairwise` of `≤` on keys);
and `key` is a join key for these inputs (`hkey`): compatible tuples of `r` and `s` have equal
keys. Every compatible pair of input occurrences, duplicates within equal-key groups included,
yields exactly one output occurrence. Needs `[Fintype A]` and `[DecidableEq D]`.
