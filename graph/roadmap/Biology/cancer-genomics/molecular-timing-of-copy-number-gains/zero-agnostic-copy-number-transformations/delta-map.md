# Delta map

**Delta map** (Schmidt, Sashittal and Raphael 2023, Definition 5). The delta map
`Δ : ℤⁿ → ℤⁿ⁺¹` sends a copy number profile `p` to the differences of adjacent copy numbers after
appending a diploid locus, of copy number `2`, to each end of `p`: with
`(2, p 0, …, p (n - 1), 2)` the padded profile, the entry `i : Fin (n + 1)` is the padded entry
`i + 1` minus the padded entry `i`. For `n ≥ 1` this reads `Δ(p) 0 = p 0 - 2`,
`Δ(p) i = p i - p (i - 1)` for `0 < i < n`, and `Δ(p) n = 2 - p (n - 1)`; for `n = 0` it is the
single entry `0`.
