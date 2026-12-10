# Theorem 1, newly arising mutations (Eq. (7)): the right-hand side

For per-capita birth
rate `b`, death rate `d`, mean `m` of the `Poisson(m)` numbers of new mutations of each daughter
cell, `N₀` cells at time `0` and `N(t') = N₀ e^{(b-d)t'}`,
`sfsNew m b d N₀ t k = (1 - p(N₀ → 0, t))⁻¹ ∫_0^t 2 m b N(t') p(1 → k, t - t') dt'`.
By the source's Theorem 1, for `0 ≤ b`, `0 ≤ d`, `0 ≤ t`, `N₀ ≥ 1` and `k ≥ 1` this is the
expected number of mutations that arise during `[0, t]` and are carried by exactly `k` cells at
time `t`, conditioned on survival to time `t`: divisions happen at rate `b N(t')`, each gives
`2 m` new mutations on average, and a mutation that arises at time `t'` on one cell is carried by
`k` cells at time `t` when that cell's family has `k` cells after time `t - t'`.

## Sources

- A. Stein and B. Werner, Genetics 230 (2025) iyaf101, PMC12341898, Theorem 1, Eq. (7).
