# Table Max

`tableMax σ o e xs ys = max {M(i,j) | 0 ≤ i ≤ xs.length, 0 ≤ j ≤ ys.length}`, where
`M(i,j)` is the first (no open gap) component of `scoreRows σ o e xs ys` at row `i`, column `j`.
This lets an alignment start at any suffix pair, including the pair of empty suffixes. Each of
the `(xs.length + 1) * (ys.length + 1)` cells uses a constant number of additions and comparisons.

## Sources

- O. Gotoh (1982), *An improved algorithm for matching biological sequences*.
- T. F. Smith and M. S. Waterman (1981), *Identification of common molecular subsequences*.
