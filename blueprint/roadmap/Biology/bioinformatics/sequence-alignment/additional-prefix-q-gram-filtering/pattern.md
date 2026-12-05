# Pattern over a block partition

For block widths `w : Fin b → ℕ`, a pattern of length
`k` consists of block indices `block 0 < block 1 < ⋯ < block (k - 1)` in `Fin b`, numbered from
`0`, and, for each `t < k`, a word `word t`, a list over `α` of length `w (block t)`.

## Sources

- K. Shimizu and K. Tsuda, *SlideSort: all pairs similarity search for short reads*, Bioinformatics 27(4) (2011), 464–470, Section 2.
