# Conjecture

Erdős Problem: Is `Υ(x₁,…,xₙ) ≪ log n` uniformly?
For `x₁,…,xₙ ∈ [-1,1]` distinct let `l_k` be as above and
`Υ = min_{0 ≤ i ≤ n} max_{x ∈ [x_i,x_{i+1}]} ∑_k |l_k(x)|`
with `x₀ = -1`, `x_{n+1}=1` and intervals formed after sorting.
`≪` is rendered as `∃ absolute C>0 ∀ n≥2 ∀ distinct nodes in [-1,1], Υ ≤ C·log n`.
Formally `Υ ≤ B` is encoded as existence of a strictly monotone
rearrangement `y` with the same range as `x` and an index `i : Fin (n+1)`
such that `∑_k|l_k(t)| ≤ B` for every `t` in the closed interval
`[z_i, z_{i+1}]` where `z = extendedNode y`. This is equivalent to
`min_i max_{[z_i,z_{i+1}]} ≤ B`; the Lebesgue function is
permutation-invariant so it may be evaluated at the original `x`.
