# Adjoint system of the tumour control problem

For a control `ū` with state
`(μ̄, φ̄, σ̄)`, `(p, q, r)` solves the adjoint system (5.4)–(5.8) if: `p, r ∈ L^∞(Q)` have time
derivatives `pₜ, rₜ` with zero terminal values (`α p(T) = 0`, `r(T) = 0`) and Neumann Laplacians
`Lp, Lr` with spatial weak partial derivatives `Dᵢp, Dᵢr`; `q` has spatial weak partial derivatives
`Dᵢq` and
`q ∈ L^∞(0, T; L²(Ω))`; almost everywhere in `Q`
`-α pₜ - Lp - q + P(φ̄)(p - r) = 0` and `-rₜ - Lr - χ q - P(φ̄)(p - r) = 0`; and (5.4) with
`(p + β q)(T) = b₂ (φ̄(T) - φ̂_Ω)` holds weakly: for every space-time test function `ψ` supported
in `ℝ³ × (0, ∞)`, with `∂ᵢψ(z) = Dψ(z)(eᵢ, 0)` and `∂ₜψ(z) = Dψ(z)(0, 1)`,
`∫_Q (p + β q) ∂ₜψ + ∫_Q ∑ᵢ Dᵢq ∂ᵢψ - χ ∫_Q ∑ᵢ Dᵢr ∂ᵢψ + ∫_Q c ψ
  = b₁ ∫_Q (φ̄ - φ̂_Q) ψ + b₂ ∫_Ω (φ̄(·, T) - φ̂_Ω) ψ(·, T)`,
with `c = F''(φ̄) q + 𝕙'(φ̄) ū₁ p - P'(φ̄)(σ̄ + χ(1 - φ̄) - μ̄)(p - r) + χ P(φ̄)(p - r)`.

## Sources

- P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 5, (5.4)–(5.8) and Theorem 5.2 (the weak form of the first equation).
