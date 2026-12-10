# Count Transition

Source equation (5.1): independent binomial updates of the active and inactive centers.
From count `m`, the next count is `Bin(m, f⁺(m/N²)) + Bin(N² − m, f⁻(m/N²))`, taken in
`Fin (N² + 1)` by `Fin.ofNat`. For `N = 0`, density is extended by zero.
