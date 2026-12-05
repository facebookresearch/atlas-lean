# Characterization of the leftmost smallest `t`-mer

For an order `ord` on `t`-mers,
a string `s` of length `n` and a start `y` with `y + t ≤ n`, if the `t`-mer at `y` is at most
every `t`-mer of `s` under `ord` and strictly smaller than every `t`-mer starting before `y`, then
`minimizerPos ord s = y`.

## Sources

- R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm", *Algorithms for Molecular Biology* 20 (2025) 4, Section "The open-closed minimizer" (leftmost smallest `k`-mer). https://doi.org/10.1186/s13015-025-00270-0
