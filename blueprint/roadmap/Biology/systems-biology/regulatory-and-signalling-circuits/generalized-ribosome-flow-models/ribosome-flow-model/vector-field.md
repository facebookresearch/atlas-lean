# Vector Field

The ribosome flow vector field: for occupancies `x₁, …, xₙ` and rates `λ₀, …, λₙ`
(`λ₀` the initiation rate, `λₙ` the exit rate), its component at site `k` is
`λ_{k-1} x_{k-1} (1 - x_k) - λ_k x_k (1 - x_{k+1})`, with boundary occupancies `x₀ = 1` and
`x_{n+1} = 0`, so the first site receives `λ₀ (1 - x₁)` and the last site loses `λₙ xₙ`.
Coordinate `i` of `x` and of the vector is site `i + 1`, and `rates j` is `λⱼ`.
