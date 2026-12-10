# The centring diverges as the seeding rates vanish

Let `M` be a model whose type graph is
acyclic, whose root is not the target and whose root fitness is positive, `λ > 0`. Let
`s_k → 0` be seeding rates such that the total target weight `φ_N` of `M.withSeeding s_k` is
positive for every `k`. Then the centring `μ` of `M.withSeeding s_k` tends to `∞`.

## Sources

- M. D. Nicholson, T. Antal, *PLoS Computational Biology* 15(4) (2019) e1006866, Theorem 1 (`μ = (1/λ) log (λ² / (α φ_N))` as the target seeding rates tend to `0`).
