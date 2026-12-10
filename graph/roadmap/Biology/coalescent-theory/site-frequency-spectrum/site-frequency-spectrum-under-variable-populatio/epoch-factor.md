# Epoch Factor

At zero-based epoch `j`, the pair-survival factor is
`exp(−(start (j+1) − start j) / size j)` if `j+1 < k`; otherwise it is zero. Thus for
`k > 0` all `j ≥ k−1` give zero, including the infinite last epoch; for `k = 0` all do.
