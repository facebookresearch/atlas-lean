# Mutation-rate weight of the `k`-th generation

For mutation rates `u : ℕ → ℝ`, where
`u j` is the rate at which a type-`(j-1)` cell produces type-`j` mutants,
`mutationWeight λ₀ b u k = ∏_{j=1}^{k} u_j ^ (λ₀ / (λ₀ + (j - 1) b))`
with real powers (`Real.rpow`): the quantity `u_{1,k}` of the source.

## Sources

- R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010); arXiv:1003.1927, Section 1.1, the definition of `u_{1,k}` before Theorem 5.
