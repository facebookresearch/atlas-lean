# Payoff

The perturbed cyclic payoff, for weights `w` and strength `μ`:
`payoff n μ w i j = μ (w i - w j) + [(j + 1) mod n = i] - [(i + 1) mod n = j]`
for `i, j ∈ {0, …, n - 1}`, where `[P]` is `1` if `P` holds and `0` otherwise.
For `n ≥ 3`, the two indicators are disjoint and give `1` when `j = i - 1` and `-1`
when `j = i + 1`, with indices modulo `n`.
