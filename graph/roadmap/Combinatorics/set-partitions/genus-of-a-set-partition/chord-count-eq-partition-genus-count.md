# `c_g(m)` counts set partitions into blocks of size `2` by genus

For all `g` and `m`,
`chordCount g m = MetaMathlibExt.partitionGenusCount (2 * m) (Multiset.replicate m 2) g`. A linear
chord diagram on `2m` vertices is the set partition of `{0, …, 2m - 1}` into its `m` chords,
encoded by the increasing-cycle permutation whose cycles are the chords (the involution itself),
and by `PartialChordDiagram.genus_eq_setPartitionGenus` the two genera agree.

## Sources

- T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*, arXiv:1606.06956 (2016), Section 2 (the numbers `c_g(n)`); R. Coquereaux and J.-B. Zuber, *Counting partitions by genus: a compendium of results*, Journal of Integer Sequences 27 (2024), Article 24.2.6, Section 2.4 (the numbers `C_{n,[α]}^{(g)}`).
