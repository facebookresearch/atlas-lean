# Rayleigh bound on the column space

For a real `m × k` loading matrix `Γ`, a symmetric
`k × k` matrix `V` and `S = Γ V Γᵀ`, suppose that `λ_k(S) ≥ τ > 0`, where `k` is the number of
columns of `Γ` and `λ_k` the `k`-th largest eigenvalue (`sortedEigenvalue`). Then `S` has quadratic
form at least `τ ‖y‖²` on the column space of `Γ`: `τ ‖Γ c‖² ≤ (Γ c)ᵀ S (Γ c)` for every `c ∈ ℝ^k`.

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Appendix A, proof of Proposition 1.
