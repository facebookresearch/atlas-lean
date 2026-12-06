# Neumann Laplacian on `Ω`

For `v, w : ℝ³ → ℝ`, `IsNeumannLaplacian Ω v w` holds when
`v, w ∈ L²(Ω)`, `v` has weak partial derivatives `Dᵢv ∈ L²(Ω)` on `Ω`
(`IsWeakPartialDerivOn`), and `∫_Ω ∑ᵢ Dᵢv ∂ᵢψ = -∫_Ω w ψ` for every `C^∞` compactly supported
`ψ : ℝ³ → ℝ`. Here `w` plays `Δv`; the test functions need not vanish on `∂Ω`, as the source's
tests `v ∈ V = H¹(Ω)` need not.

## Sources

- J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13, arXiv:2306.06389v1, Section 1, (1.10) (the space `W₀ = {v ∈ H²(Ω) : ∂ₙv = 0 on Γ}`), and Section 3, (3.10)–(3.12) (test functions `v ∈ V`).
