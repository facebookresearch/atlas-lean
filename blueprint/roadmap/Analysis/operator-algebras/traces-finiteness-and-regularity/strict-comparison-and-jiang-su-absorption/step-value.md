# Step Value

The value at `t ∈ [0, 1]` of the connecting map on `f`: `u t * D * star (u t)`, where `D` is the
block-diagonal matrix with the block `f (eigenvalue m i t)` at each index `i` of `m` (`t / 2` on the
`lower` blocks, `(t + 1) / 2` on the `upper` blocks and `1 / 2` on the `middle` blocks), reindexed
by `e₀ = zeroIndexEquiv m`, and `u` is the path of unitaries, fixed by classical choice, from
`permutationUnitary (e₀.symm.trans e₀)` (the identity) to `permutationUnitary (e₀.symm.trans e₁)`,
with `e₁ = oneIndexEquiv m`.
