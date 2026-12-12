# ℓ-gram of a word at a position

For a word `x = x_0 x_1 ⋯ x_{N+k-1}` of length `N + k`
and a position `i < N`, the `(k + 1)`-gram of `x` at `i` is the substring `x_i x_{i+1} ⋯ x_{i+k}`,
as a function `Fin (k + 1) → α`. The gram length is `ℓ = k + 1`, and a word of length
`n = N + k` has its `ℓ`-grams at the `N = n - ℓ + 1` positions `0, …, N - 1`.

## Sources

- H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles", arXiv:1502.00517 (2015), Section 2.
