# Seed times

For a source `f`, gaps `e` and `k : ℕ`, with `S_k = e_0 + ⋯ + e_k`
(`PoissonProcess.arrivalTime` at `k + 1`), the seed time is
`T_k = sInf {t | 0 ≤ t ∧ S_k ≤ ∫_0^t f}` (with `sInf ∅ = 0`).

## Sources

- M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Lemma 1 (the times `T_i` of a Poisson process on `[0, ∞)` with intensity `f`).
