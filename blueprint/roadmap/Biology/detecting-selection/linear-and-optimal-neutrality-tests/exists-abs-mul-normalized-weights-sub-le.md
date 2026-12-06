# The normalized weights follow the weight functions

**The normalized weights follow the weight functions** (Ramos-Onsins et al. 2023,
Eqs. (8) and (10)): for weight functions `w`, `w'` of bounded variation on `[0, 1]` with
`∫₀¹ w = ∫₀¹ w' = 1`, there are `C` and `N` with
`|n W_i^{(n)} - (w(i / n) - w'(i / n))| ≤ C / n` for `n ≥ N` and `1 ≤ i ≤ n - 1`, where
`W_i^{(n)} = normalizedWeights w w' n i`. The normalized weights are of order `1 / n`; the factor
`n` does not change the test (`linearNeutralityTest_const_mul`).
