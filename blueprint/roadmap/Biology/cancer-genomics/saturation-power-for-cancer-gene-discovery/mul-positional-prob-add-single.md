# Moving one mutation between positions

For mutabilities `λ`, a count vector `u` with
`∑ₖ uₖ = n` and candidate mutations `i`, `j`, adding one more mutation at `i` or at `j` gives

`(uᵢ + 1) · λ j · P(u + eᵢ ∣ n + 1; λ) = (uⱼ + 1) · λ i · P(u + eⱼ ∣ n + 1; λ)`,

where `eₖ = Pi.single k 1`. Thus the positional probabilities of the two configurations are in
the ratio `(λ i / (uᵢ + 1)) : (λ j / (uⱼ + 1))`.

## Sources

- F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Online Methods, "Statistical analyses to identify driver genes", https://doi.org/10.1038/s41588-019-0572-y (PMC7031046).
