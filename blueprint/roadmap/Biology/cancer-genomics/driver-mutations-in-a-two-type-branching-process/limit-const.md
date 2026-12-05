# Limit constant of the `k`-th generation

For `g_b = g(b)`, an increment `b`, and the
birth rate `a` and net growth rate `λ` of the founding type,
`limitConst g_b b 0 a λ = 1` and `limitConst g_b b (k + 1) a λ = g_b q · stepConst a λ b · C ^ e`
with `q = (λ + (k + 1) b) / λ`, `e = λ / (λ + b)` and `C = limitConst g_b b k (a + b) (λ + b)`
(real powers): the recursion for `c_k(λ₀, b)` in the source's proof of Theorem 5.

## Sources

- R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010); arXiv:1003.1927, Section 4, proof of Theorem 5 and the display after it.
