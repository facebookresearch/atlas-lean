# Weak solution of the adjoint system

**Weak solution of the adjoint system** for the control `w` with state `X`, following (4.15)
and its weak form (4.16) with the time derivative moved onto the test function.
Regularity: `p ∈ L²(0, T; H²_n)`, continuous into
`L²(Ω)` with `p(T) = α_Ω (φ(T) - φ_Ω)`; `q ∈ L²(Q)`; `r ∈ L²(0, T; H¹)` with lateral trace `rΓ`,
and, if `β > 0`, continuous into `L²(Ω)` with `r(T) = 0`; `s ∈ L²(0, T; X(Ω))`. Equations, for
every `θ ∈ C_c^∞((0, T))`, every `ζ ∈ H²_n(Ω)` (resp. `ζ ∈ H¹(Ω)` with trace `ζΓ`) and every
`η ∈ X(Ω)`, with `𝒲 = 𝒞(ℰ(u) - ℰ̄ - φℰ*)`:

* `∫_Q θ' p ζ - θ q Δζ + θ (𝒢 - f₁) ζ = 0`;
* `∫_Q θ (-q ζ + ∇p · ∇ζ) = 0`;
* `∫_Q β θ' r ζ + θ (∇r · ∇ζ + B r ζ + 𝒦 ζ) + ∫_Σ θ κ rΓ ζΓ = 0`;
* `∫_Q θ (𝒞(ℰ(s) + ℋ) : ∇η - α_ℰ n(x, φ) 𝒞𝒲 : ∇η) = 0`,

The term `α_ℰ n(x, φ) 𝒞𝒲 : ∇η` stands for the pairing `(f₂, η)` of (4.16) with
`f₂ = -div(α_ℰ n(·, φ) 𝒞𝒲)`.

## Sources

- H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), (4.15) and Theorem 6, (4.16).
