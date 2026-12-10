# Particular density on a string

For a sampling scheme `f` and a string `s` of
length `n = m + (w + k - 1)`, it is the number of distinct selected positions over the number of
`k`-mers of `s`:

`|{i + f W_i : 0 ≤ i ≤ m}| / (m + w)`,

where `m + w = n - k + 1` for `w ≥ 1`. At `m + w = 0`, Lean's convention `x / 0 = 0` gives `0`.

## Sources

- R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm", *Algorithms for Molecular Biology* 20 (2025) 4, Section "Preliminaries" (particular density). https://doi.org/10.1186/s13015-025-00270-0
