# Number of reads needed for coverage

For a sequence length `n`, a read length `L` and
`δ : ℝ`, `coverageNumber n L δ = sInf {N | 1 - δ ≤ coverProb n L N}`, the source's
`N_cov(n, L, δ)`: the least number of reads of length `L` that cover a sequence of length `n`
with probability at least `1 - δ` (`sInf ∅ = 0` in `ℕ`).

## Sources

- S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads", arXiv:1601.07086 (2016), Section 3, the definition of `N_cov = N_cov (n, L, δ)`.
