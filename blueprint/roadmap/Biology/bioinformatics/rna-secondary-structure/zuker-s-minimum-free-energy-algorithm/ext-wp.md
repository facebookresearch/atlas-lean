# Partitionable exterior energy

`W^p(i, j)` on `[i, i + len)`: the least of `W(i, j - 1)` and
`W(i, k - 1) + W(k, j)` over `i < k < j`, the energy of the best structure that splits into two
independent parts; `⊤` when `len ≤ 1`.

## Sources

- S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient calculation of the MFE" (recursion for `W^p`).
