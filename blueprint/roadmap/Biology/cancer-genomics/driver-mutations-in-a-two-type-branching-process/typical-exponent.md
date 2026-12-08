# Typical-size exponent of the `k`-th generation

For net growth rate `λ₀`, maximal
fitness increment `b` and generation `k`,
`typicalExponent λ₀ b k = ∑_{j=0}^{k-1} (λ₀ + k b) / (λ₀ + j b)`,
the quantity written `k + p_k` in the source (Lean's `x / 0 = 0` convention applies).

## Sources

- R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, *Evolutionary dynamics of tumor progression with random fitness values*, Theor. Popul. Biol. 78 (2010); arXiv:1003.1927, Section 1.1, the definition of `p_k` before Theorem 5.
