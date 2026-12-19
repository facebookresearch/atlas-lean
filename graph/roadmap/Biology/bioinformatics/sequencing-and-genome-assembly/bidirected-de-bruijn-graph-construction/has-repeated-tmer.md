# Repeated `t`-mer

A string `s` of length `n` has a repeated `t`-mer when there
are starts `x ≠ y` with `x + t ≤ n` and `y + t ≤ n` such that `s[x..x+t) = s[y..y+t)`.

## Sources

- R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm", *Algorithms for Molecular Biology* 20 (2025) 4, Lemma 1 (two identical `t`-mers in a window). https://doi.org/10.1186/s13015-025-00270-0
