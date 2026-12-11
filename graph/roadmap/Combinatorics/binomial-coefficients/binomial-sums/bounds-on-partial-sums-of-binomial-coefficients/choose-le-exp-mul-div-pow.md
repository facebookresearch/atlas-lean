# `C(N, n)` is at most `(e N / n) ^ n`

For natural numbers `1 ≤ n ≤ N`,
`C(N, n) ≤ (e N / n) ^ n` in the real numbers: `C(N, n)` is one term of the partial sum
`∑_{j ≤ n} C(N, j)`, which `Real.sum_choose_le_exp_mul_div_pow` bounds by `(e N / n) ^ n`.
