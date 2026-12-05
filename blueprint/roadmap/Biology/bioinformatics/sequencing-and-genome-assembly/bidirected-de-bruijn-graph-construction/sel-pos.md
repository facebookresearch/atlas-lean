# Absolute selected position

For a sampling scheme `f`, a string `s` of length
`m + (w + k - 1)` and `i ≤ m`, the `k`-mer selected in the window `W_i` starts at position
`i + f W_i` of `s`. For `i > m`, where there is no window, the value is `0`.

## Sources

- R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm", *Algorithms for Molecular Biology* 20 (2025) 4, Section "Preliminaries" (selected positions `i + f(W_i)`). https://doi.org/10.1186/s13015-025-00270-0
