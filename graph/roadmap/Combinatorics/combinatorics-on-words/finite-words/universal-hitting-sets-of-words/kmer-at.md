# `k`-mer of a string at a position

For a string `s : Fin n → α`, a position `i` and
`h : i + k ≤ n`, this is the substring of length `k` starting at `i`, the map `j ↦ s (i + j)` on
`Fin k`. Positions start at `0`.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021) 395–409, Section 2.1.1 (substrings `S[n, l]`). https://doi.org/10.1089/cmb.2020.0432
