# Cont Grid Tri Param

For `γ ≥ 1` and any natural `k`, this triangular parameter has top `contGridPrice γ n k`
and scale `exp (contGridIncrement γ n k) - 1`. Only `k ≤ contGridLast n` indexes a buyer in the
finite grid. On that range its atom mass is the source's quantile `q_k` (`contGridTriParam_atom`).

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Definition 1, using `N = n + 1` and indexing the grid prices in increasing order.
