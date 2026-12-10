# Multiloop fragments with two or more branches

`WM²(i, j)` on `[i, i + len)`: the least of
`WM(i, k - 1) + WM(k, j)` over `i < k ≤ j`.

## Sources

- S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Results, "Time and space efficient calculation of the MFE" (recursion for `WM²`).
