# The p-value as a sum over scenarios

For a regional law `q`, mutabilities `λ` and an
observed count vector `v₀`, the nucleotide-context `p`-value is the sum of the joint null
probabilities `P(v)` over the count vectors `v` with `∑ᵢ v₀ᵢ ≤ ∑ᵢ vᵢ` and `P(v) < P(v₀)`:
`p(v₀) = ∑'_v 1[v ∈ extremeSet q m v₀] · P(v)`.

## Sources

- F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for identifying driver genes in cancer", https://doi.org/10.1038/s41588-019-0572-y (PMC7031046).
