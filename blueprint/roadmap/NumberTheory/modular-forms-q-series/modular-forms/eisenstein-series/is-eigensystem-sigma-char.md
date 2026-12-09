# Twisted divisor sums are formal Hecke eigensystems

For `k : ℕ` and Dirichlet characters
`ψ` modulo `u` and `φ` modulo `v`, the sequence `σ_k^{ψ,φ}` satisfies
`FormalHecke.IsEigensystem` with coefficient of the Hecke recurrence `ψ(ℓ) φ(ℓ) ℓ ^ k`:
`σ_k^{ψ,φ}(1) = 1`, and for every prime `ℓ` and every `n`,
`σ_k^{ψ,φ}(ℓ n) + ψ(ℓ) φ(ℓ) ℓ ^ k σ_k^{ψ,φ}(n / ℓ) = σ_k^{ψ,φ}(ℓ) σ_k^{ψ,φ}(n)`,
the middle term read as `0` when `ℓ ∤ n`. Here `σ_k^{ψ,φ}(ℓ) = ψ(ℓ) + φ(ℓ) ℓ ^ k`
(`sigmaChar_prime`). The coefficient `ψ(ℓ) φ(ℓ) ℓ ^ k` is not the value of the nebentypus: for the
trivial characters it is `ℓ ^ k`, while the character value at a good prime is `1`.
