# Exterior table on intervals

For a table `V` of energies of structures closed by the outer
pair, `extW V i len` is the minimum energy `W(i, j)` on the interval `[i, i + len)` (positions
`i, …, j` with `j = i + len - 1`): `0` when `len ≤ 1`, and otherwise the least of `V(i, j)`,
`W(i, j - 1)` (base `j` unpaired) and `W(i, k - 1) + W(k, j)` over `i < k < j`.

## Sources

- S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Methods, "Preliminaries on loop-based RNA folding" (recursion for `W`) and Results, "Time and space efficient calculation of the MFE" (recursions for `W` and `W^p`).
