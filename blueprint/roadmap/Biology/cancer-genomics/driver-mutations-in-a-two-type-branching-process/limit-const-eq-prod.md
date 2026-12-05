# Unrolled form of the `k`-th limit constant

For `g(b) ≥ 0`, an increment `b ≥ 0`, a
birth rate `a₀ ≥ 0`, a net growth rate `λ₀ > 0` and a generation `k`, with `λ_j = λ₀ + j b`
and `a_j = a₀ + j b`,
`c_k(λ₀, b) = ∏_{j=1}^{k} (g(b) (λ_k / λ_{j-1}) c_{h,j}) ^ (λ₀ / λ_{j-1})`,
where `c_{h,j} = stepConst a_{j-1} λ_{j-1} b`. For `k = 1` it is `firstConst` (`limitConst_one`).

## Sources

- R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010); arXiv:1003.1927, Section 4, the recursion for `c_k(λ₀, b)` after the proof of Theorem 5.
