# Theorem 1, preexisting mutations (Eq. (8)): the right-hand side

For per-capita rates `b`,
`d`, `N₀` cells at time `0` and `sfsInit k'` mutations carried by exactly `k'` of them,
`sfsPre b d N₀ t sfsInit k = (1 - p(N₀ → 0, t))⁻¹ ∑_{k'=1}^{N₀} sfsInit k' p(k' → k, t)`.
By the source's Theorem 1, for `0 ≤ b`, `0 ≤ d`, `0 ≤ t`, `N₀ ≥ 1` and `k ≥ 1` this is the
expected number of those mutations carried by exactly `k` cells at time `t`, conditioned on
survival to time `t`, when `sfsInit` is the expected initial spectrum: the carriers of a mutation
form a subpopulation that grows from `k'` cells as an independent linear birth–death process.

## Sources

- A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Theorem 1, Eq. (8).
