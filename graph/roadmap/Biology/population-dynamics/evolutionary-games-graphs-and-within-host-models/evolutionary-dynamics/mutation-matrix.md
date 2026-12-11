# Class mutation matrix of Eigen's quasispecies model

For an alphabet size `κ`, a genome
length `ℓ` and a real `q`, put `p = q / (κ - 1)`, with `q / 0` read as `0`. The entry for classes
`i, k ∈ {0, …, ℓ}` is `M(i, k) = ∑ C(i, b) pᵇ (1 - p)^(i - b) C(ℓ - i, c) qᶜ (1 - q)^(ℓ - i - c)`,
the sum over the pairs `0 ≤ b ≤ i`, `0 ≤ c ≤ ℓ - i` with `i - b + c = k`.

Dalmau (2017), Section 2, defines `M(i, k) = P(i - Bin(i, q/(κ-1)) + Bin(ℓ - i, q) = k)`, with
independent binomial laws, for an alphabet of `κ` letters, mutations that replace a letter by one
of the `κ - 1` others, and `q ∈ (0, 1)`.

## Sources

- J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1 (2017), Section 2.
