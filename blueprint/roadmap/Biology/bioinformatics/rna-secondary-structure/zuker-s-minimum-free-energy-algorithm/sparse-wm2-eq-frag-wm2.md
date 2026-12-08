# Sparsification of the multiloop recursion

`WM²(i, j)` equals the least of
`WM²(i, j - 1) + c` and `WM(i, k - 1) + V(k, j) + b` over the WM-candidates `[k, j]` with
`i < k < j`: `ŴM²(i, j) = WM²(i, j)` for every table `V`.

## Sources

- S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient calculation of the MFE", Lemma 1 (recurrence for `WM²`).
