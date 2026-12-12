# The simulated fraction counts extreme scenarios

For a regional law `q`, mutabilities
`λ`, an observed count vector `v₀`, simulated scenarios `sims` and a number `k`, the simulated
fraction is the number of indices `j < k` whose scenario `sims j` has at least `∑ᵢ v₀ᵢ`
mutations and a strictly smaller joint null probability than `v₀`, divided by `k`:
`#{j < k : sims j ∈ extremeSet q m v₀} / k`.

## Sources

- F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for identifying driver genes in cancer" (fraction of random scenarios), https://doi.org/10.1038/s41588-019-0572-y (PMC7031046).
