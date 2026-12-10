# Theorem 2, preexisting mutations (Eq. (18)): the right-hand side

For per-capita rates `b`,
`d`, `N₀` cells at time `0` and `sfsInit k'` mutations carried by exactly `k'` of them,
`burdenPre b d N₀ t sfsInit = (1 - p(N₀ → 0, t))⁻¹ ∑_{k'=1}^{N₀} sfsInit k' (1 - p(k' → 0, t))`.
By the source's Theorem 2, for `0 ≤ b`, `0 ≤ d`, `0 ≤ t` and `N₀ ≥ 1` this is the expected number
of those mutations still carried by at least one cell at time `t`, conditioned on survival to
time `t`, when `sfsInit` is the expected initial spectrum.

## Sources

- A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Theorem 2, Eq. (18).
