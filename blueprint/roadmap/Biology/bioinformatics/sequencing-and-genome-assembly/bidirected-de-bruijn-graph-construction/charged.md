# Context whose windows select different `k`-mers

For a sampling scheme `f` and a
context `c` with first window `W` and second window `W'`, the `k`-mer chosen in `W` starts at
`f W` in `c` and the one chosen in `W'` at `f W' + 1`. The context is charged when these differ:
`f W ≠ f W' + 1`.

## Sources

- R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm", *Algorithms for Molecular Biology* 20 (2025) 4, Section "Analysis" of the open-closed minimizer and proof of Theorem 1 (two windows sampling a different `k`-mer). https://doi.org/10.1186/s13015-025-00270-0
