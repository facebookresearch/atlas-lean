# Site-wise Luria–Delbrück limit of mutant cell counts

Let `S` be a finite set of sites,
`u : S → Nucleotide` the initial genome, `θ ≥ 0`, and `μ n ∈ [0, 1]` mutation probabilities with
`n μ n → θ` as `n → ∞`. Then, as `n → ∞`, the mutant cell counts `(B_i^{n, μ n})_{i ∈ S}` at the
first time the population has `n` cells converge in distribution to independent counts, each
with the Luria–Delbrück distribution with parameter `2θ`: for every bounded continuous function
`f` on `S → ℕ`, `E[f(B^{n, μ n})] → ∫ f d(⊗_{i ∈ S} luriaDelbruck (2θ))`.

## Sources

- D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*, arXiv:1905.12355v3 (2020), Theorem 4.1.
