# The coalescent point process of i.i.d. branch lengths, stopped at depth `T`

Let
`H₁, H₂, …` be independent with `P(H_i > n) = F n`. The tree with node depths
`[T, H₁, …, H_{N_T - 1}]`, where `N_T = min {i ≥ 1 | H_i > T}`, is `[T, x₁, …, x_{n-1}]`
(with every `x_i ∈ [1, T]`) exactly when `H_i = x_i` for `i < n` and `H_n > T`; this event has
probability `cppTreeProb F T [T, x₁, …, x_{n-1}] = P(H > T) ∏ P(H = x_i)`.
