# Immune Source

Fast immune source term of the reduced (LDS) system, equation (2.3) of the source:
`f(M, I) = a(σ) I (b(σ)(σ - 1) + b(σ) M - I) / (α₂ I + β₂ (1 - M))`, with `a = aRate` and
`b = bRate`. The denominator vanishes at `(M, I) = (1, 0)`, where Lean's division gives `0`.
