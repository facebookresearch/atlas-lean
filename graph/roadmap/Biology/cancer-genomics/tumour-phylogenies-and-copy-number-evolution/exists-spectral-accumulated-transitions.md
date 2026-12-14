# Spectral form of `Q` and TPD as a diffusion-map distance

Let `(λ_k, ψ_k)_k` be any
orthonormal eigenbasis of `P` (for `N ≥ 1`), `P ψ_k = λ_k ψ_k`. Then some index `k₀` has
`ψ_{k₀} = ± ψ₀` and `λ_{k₀} = 1`, every other eigenvalue has `|λ_k| < 1`,

`Q = ∑_{k ≠ k₀} (λ_k / (1 - λ_k)) ψ_k ψ_kᵀ`, and
`TPD(x, y) = √(∑_{k ≠ k₀} ((λ_k / (1 - λ_k)) (ψ_k(x) - ψ_k(y)))²)`,

the Euclidean distance between the embedded points `(λ_k / (1 - λ_k) ψ_k(x))_{k ≠ k₀}`, where
`λ_k / (1 - λ_k) = ∑_{t ≥ 1} λ_k^t` sums the diffusion map over all time scales `t`. The source
defines `Q` and TPD by Eqs. (7)–(8) and calls the eigenvectors of `P` diffusion components; the
spectral form is derived here from those definitions.
