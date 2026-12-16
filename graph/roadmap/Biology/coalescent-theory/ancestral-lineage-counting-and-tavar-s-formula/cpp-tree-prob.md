# Cpp Tree Prob

`F T * ∏ (F (x_i - 1) - F x_i)` for a list `τ = [T, x₁, …, x_{n-1}]` with every `x_i ∈ [1, T]`,
and `0` for every other list. When `F n = P(H > n)` is the tail of independent branch lengths
`H₁, H₂, …`, this is `P(H > T) ∏ P(H = x_i)`, the probability that the coalescent point process
stopped at `N_T = min {i ≥ 1 | H_i > T}`, whose tree has the node depths
`[T, H₁, …, H_{N_T - 1}]`, has the node depths `τ` (`measure_cppTree_eq`).
