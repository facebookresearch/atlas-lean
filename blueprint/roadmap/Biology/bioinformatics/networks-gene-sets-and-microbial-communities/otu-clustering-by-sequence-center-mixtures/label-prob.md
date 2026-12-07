# Probability of a label vector

For a parameter `θ = (π, σ², c)` for `k` clusters and a label
vector `z : Fin N → Fin k`, `labelProb θ z = ∏ᵢ π (z i)`: the probability that independent labels
`Zᵢ` with `Pr(Zᵢ = j) = π j` take the values `z i`.

## Sources

- X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1 ("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725.
