# Second-order sufficient optimality condition for chemotactic tumour control

Assume
`Model.Assumptions` ((W1)–(W4), (S1)–(S4), (2.33)–(2.34) on a smooth bounded domain
`Ω ⊂ ℝ³`), (C1)–(C3) and (C4) `b₂ = 0`. Let `ū ∈ U_ad` have strong solution `(μ̄, φ̄, σ̄)` and
adjoint state `(p, q, r)`, satisfy the first-order condition
`∫_Q (d + b₀ ū) · (u - ū) ≥ 0` for all `u ∈ U_ad`, with `d = (-𝕙(φ̄) p, r)`,
and satisfy the coercivity condition (6.10): for some `δ, τ > 0`,
`D²J_red(ū)[k, k] ≥ δ ‖k‖²_{L²(Q)²}` for every `k` in the `τ`-critical cone `C_τ(ū)`
(`Model.IsSecondOrderCoercive`, with `D²J_red(ū)[k, k]` given by `Model.secondVariation`). Then
there are `ε₁, ε₂ > 0` such that `J(φ, u) ≥ J(φ̄, ū) + ε₁ ‖u - ū‖²_{L²(Q)²}` for every
`u ∈ U_ad` with `‖u - ū‖_{L^∞(Q)²} ≤ ε₂` and every strong solution `(μ, φ, σ)` for `u`. In
particular `ū` is a local minimizer of the reduced cost on `U_ad` in the `L^∞(Q)²` topology.

## Sources

- P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 6, (C4), (6.7)–(6.10) and Theorem 6.1.
