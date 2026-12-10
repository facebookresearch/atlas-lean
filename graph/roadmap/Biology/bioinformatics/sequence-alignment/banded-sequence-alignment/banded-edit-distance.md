# Banded edit distance

Let `s = s₁ ⋯ sₘ` and `t = t₁ ⋯ tₙ` be lists over a type with a
Boolean equality test and let `d ∈ ℕ`. The algorithm runs in the cost monad `TimeM`. For
`i = 0, …, m` it computes row `i` of the diagonal band of the edit-distance table: the list of the
values at the `2 d + 1` band positions `k = 0, …, 2 d`, position `k` being column
`j = i + k - d`, charging one operation per band position. Every value is capped at `d + 1`, and
a cell outside the band or the table, or in a row `-1` above row `0`, is read as `d + 1`. The
value at column `j < 0` or `j > n` is `d + 1`, at column `0` it is `min(i, d + 1)`, and at a
column `1 ≤ j ≤ n` it is `min(d + 1, D(i - 1, j - 1) + c, D(i - 1, j) + 1, D(i, j - 1) + 1)`,
where `D` reads the previous row and the positions to the left in the same row, and `c` is `0`
if `i ≥ 1` and the test reports `sᵢ = tⱼ`, and `1` otherwise. The result is `d + 1` when
`|m - n| > d`, and otherwise the value at column `n` of row `m`.

## Sources

- K. Shimizu and K. Tsuda, *SlideSort: all pairs similarity search for short reads*, Bioinformatics 27(4) (2011), 464–470, Section 2.2, for the diagonal band of width `2 d + 1`.
