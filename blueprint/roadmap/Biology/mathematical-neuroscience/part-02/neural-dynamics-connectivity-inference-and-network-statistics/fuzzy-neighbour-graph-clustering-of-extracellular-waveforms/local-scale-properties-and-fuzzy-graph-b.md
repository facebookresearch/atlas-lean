# The local scales and the bounds of the fuzzy k-nearest-neighbour graph of spike waveforms

**The local scales and the bounds of the fuzzy k-nearest-neighbour graph of spike
waveforms.** Let `xᵢ` be waveforms in a pseudometric space, each with a set of `k` neighbours,
let `ρᵢ = min {d(xᵢ, xⱼ) : xⱼ a neighbour of xᵢ, d(xᵢ, xⱼ) > 0}`, and assume that every point
has a neighbour at positive distance and that fewer than `log₂ k` of its neighbours lie within
distance `ρᵢ`; then `k ≥ 3`, since the neighbour at distance `ρᵢ` is one of those within distance
`ρᵢ`, so that `1 < log₂ k`. Then at each `i` the function
`σ ↦ ∑ⱼ exp(-max(0, d(xᵢ, xⱼ) - ρᵢ)/σ)` over the neighbours of `xᵢ` is strictly increasing and
continuous on `(0, ∞)`, tends to the number of neighbours within distance `ρᵢ` as `σ → 0⁺` and to
`k` as `σ → ∞`, and takes the value `log₂ k` at a unique `σᵢ > 0`. For any scales `σᵢ > 0`
solving these equations, with `a_{ij}` and `B = A + Aᵀ - A ∘ Aᵀ` as in
`exists_unique_localScale_and_fuzzyGraph`, every entry of `B` lies in `[0, 1]` and
`b_{ij} ≥ max(a_{ij}, a_{ji})`.

Derived here, not stated in the source: E. K. Lee et al., "Non-linear dimensionality reduction on
extracellular waveforms reveals cell type diversity in premotor cortex", eLife 10 (2021), e67490,
`https://doi.org/10.7554/eLife.67490`, Appendix 1, "UMAP dimensionality reduction", "Graph
construction", set `σᵢ` "such that" the equation holds, without stating that it has a solution or
a unique one, and state no bounds on the entries of `B`.
