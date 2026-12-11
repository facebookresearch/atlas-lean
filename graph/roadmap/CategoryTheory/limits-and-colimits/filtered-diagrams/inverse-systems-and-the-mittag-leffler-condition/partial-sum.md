# Partial Sum

The partial sums `partialSum f y k n = ∑_{j < k} (f n ∘ ⋯ ∘ f (n + j - 1)) (y (n + j))` of a
family `y ∈ ∏ A n`, defined by recursion on `k`: `0` for `k = 0`, and
`y n + f n (partialSum f y k (n + 1))` for `k + 1`.
