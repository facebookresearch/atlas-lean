# A mutation at a less mutable position is less probable

For mutabilities `λ` on a
gene, a count vector `u` with `∑ₖ uₖ = n` and candidate mutations `i`, `j` that `u` hits equally
often (`uᵢ = uⱼ`, for instance both unmutated), if `λ i < λ j` then placing the additional
mutation at `i` gives a strictly smaller positional probability than placing it at `j`:
`P(u + eᵢ ∣ n + 1; λ) < P(u + eⱼ ∣ n + 1; λ)`, where `eₖ = Pi.single k 1`. In this sense a
mutation at a low-mutability ("unusual") nucleotide context is improbable for a passenger.

## Sources

- F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for identifying driver genes in cancer", and Discussion, https://doi.org/10.1038/s41588-019-0572-y (PMC7031046).
