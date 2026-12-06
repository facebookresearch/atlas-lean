# Unique anchors in a window

For an alphabet of size `σ ≥ 2` and
`ε > 0`, the probability that a uniformly random window of `w + k - 1` characters, which holds
`w + k - t` `t`-mers, contains two identical `t`-mers is `o(1 / (w + k - 1))` when
`t > (3 + ε) log_σ (w + k - 1)`: for every `δ > 0` there is `L₀` such that it is at most
`δ / (w + k - 1)` for all `w`, `k`, `t` with `w + k - 1 ≥ L₀` and
`t > (3 + ε) log_σ (w + k - 1)`.

## Sources

- R. Groot Koerkamp, D. Liu, G. E. Pibiri, "The open-closed mod-minimizer algorithm", *Algorithms for Molecular Biology* 20 (2025) 4, Section "The large-k case: the extended mod-minimizer", Lemma 1. https://doi.org/10.1186/s13015-025-00270-0
