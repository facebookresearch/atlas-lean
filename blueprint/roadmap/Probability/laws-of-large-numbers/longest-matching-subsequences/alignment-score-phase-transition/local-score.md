# Local score

`M_n`, the best optimal score over pairs of nonempty contiguous regions
`X_{i+1} … X_{i+l}` and `Y_{j+1} … Y_{j+l'}` of the first `n` letters: `1 ≤ l`, `i + l ≤ n`,
`1 ≤ l'` and `j + l' ≤ n`, as in equations (1)–(2) (pp. 203–204, `1 ≤ g + 1 ≤ g + i ≤ n` and
`1 ≤ h + 1 ≤ h + j ≤ n`). The paper defines `M_n` for `n ≥ 1`; for `n = 0` there is no such pair
and `M_0` is `sSup ∅ = 0`, Lean's value for an empty supremum. The theorems below are limits as
`n → ∞`, which that value does not affect. `Cslib.Algorithms.Lean.localScore` is the
integer-valued counterpart over pairs of infixes, but it admits empty infixes, so it is never
below `0`, the score of two empty words.
