# The p-value as regional tail times conditional context probability

For a regional
law `q`, mutabilities `λ` and an observed count vector `v₀` with `n₀ = ∑ᵢ v₀ᵢ` mutations, the
`p`-value factors into the regional tail probability `P(N ≥ n₀) = q{n : n₀ ≤ n}` and the
conditional null probability, given at least `n₀` mutations, of a strictly smaller joint null
probability than `v₀`:

`p(v₀) = P(N ≥ n₀) · P(P(V) < P(v₀) ∣ N ≥ n₀)`,

where `V` has the joint null law `nullLaw q m` and `N = ∑ᵢ Vᵢ`.

## Sources

- F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for identifying driver genes in cancer" (scenarios with `n_g` or more nonsynonymous mutations), and Online Methods, "Statistical analyses to identify driver genes" (fourth step), https://doi.org/10.1038/s41588-019-0572-y (PMC7031046).
