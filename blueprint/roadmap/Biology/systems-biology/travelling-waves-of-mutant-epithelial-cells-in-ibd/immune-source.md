# Immune Source

Fast immune source term of the reduced (LDS) system, equation (2.3) of the source:
`f(M, I) = a(σ) I (b(σ)(σ - 1) + b(σ) M - I) / (α₂ I + β₂ (1 - M))`, with `a = aRate` and
`b = bRate`. The source defines `f` by (2.3) for `(M, I) ∈ [0, 1]²`, with `β₁, β₂, α₂ > 0` and
`σ = α₂ / (β₁ β₂)`. Here `f` is defined for all real arguments, with `β₁` and `σ` independent, and
is `0` wherever `α₂ I + β₂ (1 - M) = 0`, which for `α₂, β₂ > 0` and `(M, I) ∈ [0, 1]²` happens
only at `(M, I) = (1, 0)`.
