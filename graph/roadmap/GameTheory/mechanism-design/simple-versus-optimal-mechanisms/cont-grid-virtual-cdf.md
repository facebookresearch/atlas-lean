# Cont Grid Virtual CDF

The product of `1 - q_k` over the active indices `k`, where
`q_k = triangularMonopolyQuantile v_k d_k` with `v_k = contGridPrice γ n k` and
`d_k = contGridIncrement γ n k`. For `γ ≥ 1` and `x > 1` this is the distribution function at `x`
of the largest virtual value of the finite triangular instance: buyer `k` has the virtual value
`v_k` with probability `q_k`, independently of the others, and a nonpositive virtual value
otherwise. For `γ < 1` it need not be a probability.
