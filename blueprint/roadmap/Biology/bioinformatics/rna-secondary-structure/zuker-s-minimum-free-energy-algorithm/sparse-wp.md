# Sparsified partitionable exterior energy

`Ŵ^p(i, j)` on `[i, i + len)`: the least of
`W(i, j - 1)` and `W(i, k - 1) + V(k, j)` over the W-candidates `[k, j]` with `i < k < j`; `⊤` when
`len ≤ 1`.

## Sources

- S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient calculation of the MFE" (sparsified recurrence for `Ŵ^p`).
