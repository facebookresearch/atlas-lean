# Deterministic total: the exact multinomial test of positions

If the regional law is
the point mass at `n` (no uncertainty in the number of mutations), and the observed count
vector `v₀` has exactly `n` mutations, the nucleotide-context `p`-value is the total positional
probability of the placements of `n` mutations that are strictly less probable than the
observed one:

`p(v₀) = ∑_{v : ∑ᵢ vᵢ = n, P(v ∣ n; λ) < P(v₀ ∣ n; λ)} P(v ∣ n; λ)`,

the sum running over the finite set `piAntidiag univ n` of count vectors with total `n`.

## Sources

- F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for identifying driver genes in cancer" (second factor of Eq. (1)), https://doi.org/10.1038/s41588-019-0572-y (PMC7031046).
