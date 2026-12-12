# Two-sided estimate of `L(n, k)`

For an alphabet of size `σ` and `n ≤ σ^k`,
`n log₂ (σ^k / n) ≤ L(n, k) ≤ n log₂ (σ^k / n) + n log₂ e`, from
`(N / n) ^ n ≤ C(N, n) ≤ (e N / n) ^ n` with `N = σ^k`.

## Sources

- R. Chikhi, J. Holub and P. Medvedev, *Data structures to represent a set of k-long DNA sequences*, ACM Comput. Surv. 54(1) (2022), doi:10.1145/3445967 (arXiv:1903.12312v4), Section 6.
