# The `t`-mer of a string at a start

For a string `s` of length `n` over `α`, a map
`Fin n → α`, a length `t` and a start `x` with `x + t ≤ n`, this is the substring `s[x..x+t)`,
the map `j ↦ s (x + j)` on `Fin t`. Positions start at `0`.

## Sources

- R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm", *Algorithms for Molecular Biology* 20 (2025) 4, Section "Preliminaries" (substrings `S[i..j)`). https://doi.org/10.1186/s13015-025-00270-0
