# Data of the elastic phase-field control problem

The domain `Ω ⊆ ℝᵈ` with boundary parts
`ΓD` (clamped) and `ΓN` (traction), the horizon `T`; the constants `β`, `B`, `κ`, `χ`,
`λ_a = lamA`, `λ_p = lamP`, `λ_c = lamC`, `σ_c = sigC`; the elasticity tensor `𝒞 = C`, the
eigenstrain tensors `ℰ̄ = Ebar` and `ℰ* = Estar`, the traction `g = traction` on `ΓN`; the
potential `Ψ`, the functions `f, h, k : ℝ → ℝ` and `g : ℝ^{d×d} → ℝ` (`gStress`), the weight
`n(x, r)` of the stress cost; the initial data `φ₀`, `σ₀`; the targets `φ_Q`, `φ_Ω`; the cost
weights `α_Ω, α_Q, α_ℰ, γ₁, …, γ₅`; the box `w₁lo ≤ w₁ ≤ w₁hi` for the boundary supply and the bound
`wbar` of the drug schedules.

## Sources

- H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), (1.1), (1.4), (2.2) and (5.1).
