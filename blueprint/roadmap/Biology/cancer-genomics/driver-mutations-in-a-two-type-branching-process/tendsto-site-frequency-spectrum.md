# Law of large numbers for the site frequency spectrum

Let `s n` be numbers of sites with
`s n → ∞`, `u n : Fin (s n) → Nucleotide` initial genomes, `θ ≥ 0`, and `μ n ∈ [0, 1]` mutation
probabilities with `n μ n → θ` as `n → ∞`. Then the empirical distribution
`(1 / s n) ∑_{i < s n} δ_{B_i^{n, μ n}}` of the mutant cell counts over the `s n` sites, at the
first time the population has `n` cells, converges in probability, in the weak topology on
probability measures on `ℕ`, to the Luria–Delbrück distribution with parameter `2θ`: for every
neighbourhood `U` of `luriaDelbruck (2θ)`, the probability that the empirical distribution lies
in `U` tends to `1`.

## Sources

- D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*, arXiv:1905.12355v3 (2020), Theorem 4.3.
