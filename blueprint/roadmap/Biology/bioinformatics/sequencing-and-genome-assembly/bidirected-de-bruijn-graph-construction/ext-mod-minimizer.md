# Extended mod-minimizer

For `w ≥ 1` and an anchor scheme `A`, a map from windows
of `w + k - 1` characters to the starts `{0, …, w + k - t - 1}` of their `t`-mers, it selects in a
window `W` the `k`-mer starting at `A W mod w`. The source takes `t = r + ((k - r) mod w)` with
`r ≤ k`; the definition accepts any `t`.

## Sources

- R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm", *Algorithms for Molecular Biology* 20 (2025) 4, Section "The large-k case: the extended mod-minimizer", Algorithm 4. https://doi.org/10.1186/s13015-025-00270-0
