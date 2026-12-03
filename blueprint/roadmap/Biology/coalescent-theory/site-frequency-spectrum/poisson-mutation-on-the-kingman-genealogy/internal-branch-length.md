# Internal Branch Length

`S_{xu|yv}(ℓ)`: the number of ancestral chromosomes from which, at site `ℓ`, both `x` and
`u` inherit but neither `y` nor `v`, or both `y` and `v` but neither `x` nor `u`. Each ancestral
chromosome is one generation of a lineage, so in the tree of `x, y, u, v` at `ℓ` this is the
length in generations of the branches between the most recent common ancestor of `x` and `u` and
any ancestor of `y` or `v`, or between that of `y` and `v` and any ancestor of `x` or `u`: the
internal branch of the unrooted tree if it has topology `xu|yv`, and `0` otherwise. In particular,
when the inheritance at `ℓ` is tree-like, at most one of the two discordant lengths is positive
(`internalBranchLength_eq_zero_or`).
