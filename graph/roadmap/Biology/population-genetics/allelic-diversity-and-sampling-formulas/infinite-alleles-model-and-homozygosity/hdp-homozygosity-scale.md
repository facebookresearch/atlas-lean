# Hdp Homozygosity Scale

Feng–Paguyo's scale `f(β; m, r) = β ^ (1 - m) ∑_{j=1}^m [m j] Γ(j) r ^ (1 - j)`, written
`(∑_{j=1}^m [m j] Γ(j) / r ^ (j - 1)) / β ^ (m - 1)`, where `[m j]` is the unsigned Stirling number
of the first kind `Nat.stirlingFirst m j`. In the central limit theorem for the homozygosity of the
hierarchical Dirichlet process (Feng–Paguyo 2025, Theorem 1.1), the centring is
`hdpHomozygosityScale m β (α / β)` and the normalization is `hdpHomozygosityScale m β c`.
