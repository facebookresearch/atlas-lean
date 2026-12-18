# One-generation step constant

For a birth rate `a`, a net growth rate `λ` and an
increment `b`, with `c = λ / (λ + b)`,
`stepConst a λ b = (1 / λ) ((a + b) / (λ + b)) ^ (c - 1) Γ(1 + c) Γ(1 - c)`
(real powers, `Real.Gamma`). For `a = a₀ + (j - 1) b` and `λ = λ₀ + (j - 1) b` it is the
source's `c_{h,j}`.

## Sources

- R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010); arXiv:1003.1927, Section 4, the definition of `c_{h,j}` after the proof of Theorem 5.
