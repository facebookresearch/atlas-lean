# Term count of the unsparsified exterior recursion

`W^p` on `[i, i + len)` minimizes
`len - 1` terms (`W(i, j - 1)` and the `len - 2` partitions), so over all intervals `[i, i + len)`
with `len ≥ 2` of a sequence of length `n` it reads `C(n + 1, 3)` terms, a cubic number.

## Sources

- S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Methods, "Time and space efficient bp-based folding" (the `O(n³)` time of the non-sparsified version).
