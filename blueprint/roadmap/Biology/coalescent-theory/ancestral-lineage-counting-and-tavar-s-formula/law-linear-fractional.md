# Generation sizes of a linear-fractional Galton–Watson process

Let `0 < p < 1`,
`0 ≤ r ≤ 1` and `p ≠ r`. Started from one individual, `Z_T` is `0` with probability
`1 - m ^ T F` and `k ≥ 1` with probability `m ^ T F ^ 2 (1 - F) ^ (k - 1)`, where `m = r / p` and
`F = cppTail p r 1 T = (r - p) / ((1 - p) m ^ T - (1 - r))`, which for `0 < r` is the tail
`P(H > T)` of the branch lengths of the coalescent point process (`cppTail`). These are the
masses of the linear-fractional law with `F` and `m ^ T F` in place of `p` and `r`. For `r = 0`
and `T ≥ 1`, `m ^ T = 0` and `Z_T = 0`.
