# Mod-minimizer

For `w ≥ 1` and an order `ord` on `t`-mers, it selects in a window
`W` of `w + k - 1` characters the `k`-mer starting at `x mod w`, where `x = minimizerPos ord W` is
the start of the leftmost smallest `t`-mer of `W`.

## Sources

- R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm", *Algorithms for Molecular Biology* 20 (2025) 4, Section "The large-k case: the extended mod-minimizer" (mod-sampling, Algorithm 4). https://doi.org/10.1186/s13015-025-00270-0
