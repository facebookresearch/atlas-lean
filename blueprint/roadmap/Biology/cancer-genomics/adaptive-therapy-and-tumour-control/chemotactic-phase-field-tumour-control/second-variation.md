# Second variation of the reduced tumour cost

For `b₂ = 0`, a control `ū` with state
`(μ̄, φ̄, σ̄)` and adjoint state `(p, q, r)`, a direction `k` and its linearized solution
`(η, ξ, θ)`,
`b₀ ‖k‖²_{L²(Q)²} + ∫_Q 2 P'(φ̄) ξ (θ - η)(p - r) - ∫_Q 2 𝕙'(φ̄) ξ k₁ p
 + ∫_Q (b₁ + P''(φ̄)(σ̄ + χ(1 - φ̄) - μ̄)(p - r) - 2 χ P'(φ̄)(p - r) - 𝕙''(φ̄) ū₁ p
 - F⁽³⁾(φ̄) q) ξ²`.
This expression is obtained from `D²J_red(ū)[k, k] = b₁ ∫_Q (φ̄ - φ̂_Q) ψ + b₁ ∫_Q ξ² + b₀ ∫_Q |k|²`
of (6.1)–(6.3), with `ψ` the bilinearized solution, by substituting (6.4) for
`b₁ ∫_Q (φ̄ - φ̂_Q) ψ`.

## Sources

- P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 6, (6.1)–(6.4).
