# Weak solution of the state system

**Weak solution of the state system** for the control `w`, following (1.1) and its weak form
(2.3) with the time derivative moved onto the test function.
Regularity: `φ ∈ L^∞(0, T; H¹) ∩ L²(0, T; H²_n)`, continuous into `L²(Ω)`
with `φ(0) = φ₀`; `μ ∈ L²(0, T; H¹)`; `σ ∈ L²(0, T; H¹) ∩ L^∞(Q)` with lateral trace `σΓ`, and, if
`β > 0`, continuous into `L²(Ω)` with `σ(0) = σ₀`; `u ∈ L^∞(0, T; X(Ω) ∩ W^{1,p})` for some
`p > 2`. Equations, for every `θ ∈ C_c^∞((0, T))`, every `ζ ∈ H¹(Ω)` (weak gradient `Dζ`, trace
`ζΓ`) and every `η ∈ X(Ω)`, with `𝒲 = 𝒞(ℰ(u) - ℰ̄ - φℰ*)`:

* `∫_Q -θ' φ ζ + θ (∇μ · ∇ζ - U ζ) = 0`;
* `∫_Q θ (μ ζ - ∇φ · ∇ζ - Ψ'(φ) ζ + χ σ ζ + (𝒲 : ℰ*) ζ) = 0`;
* `∫_Q -β θ' σ ζ + θ (∇σ · ∇ζ - S ζ) + ∫_Σ θ κ (σΓ - w₁) ζΓ = 0`;
* `∫_Q θ 𝒲 : ∇η - (∫_0^T θ) ∫_{Γ_N} g · ηΓ = 0`.

Here `Ψ' = deriv Ψ`.

## Sources

- H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), (1.1) and Theorem 1, (2.3).
