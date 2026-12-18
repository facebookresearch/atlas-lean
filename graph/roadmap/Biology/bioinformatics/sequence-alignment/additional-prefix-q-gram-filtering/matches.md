# A pattern matching a string with offsets

Let `w : Fin b → ℕ` be block widths, block `i`
starting at position `q i = w 0 + ⋯ + w (i - 1)` (positions and blocks numbered from `0`). A
pattern `X` of length `k` matches a list `s` with integer offsets `p : Fin k → ℤ` when, for every
`t < k`, the number `q (X.block t) + p t` is a position `n ≥ 0` and the `w (X.block t)` entries
of `s` from position `n` exist and spell the word `X.word t`.

## Sources

- K. Shimizu and K. Tsuda, *SlideSort: all pairs similarity search for short reads*, Bioinformatics 27(4) (2011), 464–470, Section 2.
