# A set of `k`-mers hits a string

A set `A` of words `Fin k → α` hits a string
`s : Fin n → α` when `kmerAt s i h ∈ A` for some position `i` with `h : i + k ≤ n`.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021) 395–409, Section 2.1.1. https://doi.org/10.1089/cmb.2020.0432
