# Recursion of the mutation-rate weights (Eq. (4.2))

For nonnegative mutation rates
`u j ≥ 0`, a net growth rate `λ₀ ≠ 0` with `λ₁ = λ₀ + b ≠ 0`, and a generation `k`,
`u_{1,k+1} = u₁ · u_{2,k+1} ^ (λ₀ / λ₁)`, where
`u_{2,k+1} = mutationWeight λ₁ b (fun j => u (j + 1)) k`
is the weight of the generations after the first, founded at net growth rate `λ₁`.

## Sources

- R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010); arXiv:1003.1927, Section 4, Eq. (4.2).
