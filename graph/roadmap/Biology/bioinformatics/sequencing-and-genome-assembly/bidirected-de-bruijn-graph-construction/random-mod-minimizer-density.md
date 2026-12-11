# Closed form for the density of the random mod-minimizer

For an alphabet of
size `σ ≥ 2` and `ε > 0`, the random mod-minimizer (the mod-minimizer for a uniformly random order
on `t`-mers) has density `(2 + (k - t) / w) / (w + k - t + 1) + o(1 / (w + k - 1))` when `w ≥ 1`,
`t ≤ k`, `t ≡ k (mod w)` and `t > (3 + ε) log_σ (w + k - 1)`: for every `δ > 0` there is `L₀` such
that for all such `w`, `k`, `t` with `w + k - 1 ≥ L₀` it has a density `d` with
`|d - (2 + (k - t) / w) / (w + k - t + 1)| ≤ δ / (w + k - 1)`.

## Sources

- R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm", *Algorithms for Molecular Biology* 20 (2025) 4, Section "The large-k case: the extended mod-minimizer", Theorem 2. https://doi.org/10.1186/s13015-025-00270-0
