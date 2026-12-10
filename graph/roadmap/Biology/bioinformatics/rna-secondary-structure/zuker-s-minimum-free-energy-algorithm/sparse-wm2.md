# Sparsified multiloop fragments

`ŴM²(i, j)` on `[i, i + len)`: the least of
`WM²(i, j - 1) + c` and `WM(i, k - 1) + V(k, j) + b` over the WM-candidates `[k, j]` with
`i < k < j`, where `b` is the branch penalty of the branch `k · j`.

## Sources

- S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient calculation of the MFE" (sparsified recurrence for `ŴM²`) and the proof of Lemma 5.
