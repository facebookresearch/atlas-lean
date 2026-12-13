# Multiloop fragment table

For a table `V`, a branch penalty `b` and an unpaired-base penalty
`c`, `fragWM V b c i len` is the minimum energy `WM(i, j)` of a multiloop fragment with at least one
branch on `[i, i + len)`: `⊤` when `len ≤ 1`, and otherwise the least of `V(i, j) + b`,
`WM(i + 1, j) + c`, `WM(i, j - 1) + c` and `WM(i, k - 1) + WM(k, j)` over `i < k ≤ j` (the split
`k = j` leaves a one-base fragment, `⊤`).

## Sources

- S. Will and H. Jabbari, "Sparse RNA folding revisited: space-efficient minimum free energy structure prediction", Algorithms Mol. Biol. 11 (2016), 7, Methods, "Preliminaries on loop-based RNA folding" (recursion for `WM`) and Results, "Time and space efficient calculation of the MFE" (recursions for `WM`, `WM^p` and `WM²`).
