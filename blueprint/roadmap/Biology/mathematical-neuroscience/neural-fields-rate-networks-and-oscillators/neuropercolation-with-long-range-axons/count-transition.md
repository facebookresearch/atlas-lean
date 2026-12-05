# Count Transition

Source equation (5.1): independent binomial updates of the active and inactive centers.
Counts are in `Fin (N² + 1)`; the binomial sum is supported on `0,…,N²`, so reduction modulo
`N² + 1` in `Fin.ofNat` does not change its law. For `N = 0`, density is extended by zero.
