# Canonical match of two strings

Let `w : Fin b → ℕ` be block widths, block `i` starting
at position `q i = w 0 + ⋯ + w (i - 1)` (positions and blocks numbered from `0`), and let
`d ∈ ℕ`. A match of lists `s` and `t` is a pair `(y, p)` of block indices
`y 0 < ⋯ < y (k - 1)` and integer offsets `p : Fin k → ℤ` with `|p m| ≤ ⌊d / 2⌋` such that, for
each `m < k`, `n = q (y m) + p m ≥ 0` and the entries of `t` at the positions
`n, …, n + w (y m) - 1` that exist are, in order, the entries of `s` at the positions
`q (y m), …, q (y m) + w (y m) - 1` that exist. The pair `(y, p)` is the canonical match when it
is a match and is lexicographically smallest among the matches of `s` and `t` with the same `k`,
compared first by `y`, as sequences of block indices, and then by `p`.

## Sources

- K. Shimizu and K. Tsuda, *SlideSort: all pairs similarity search for short reads*, Bioinformatics 27(4) (2011), 464–470, Section 2.2.
