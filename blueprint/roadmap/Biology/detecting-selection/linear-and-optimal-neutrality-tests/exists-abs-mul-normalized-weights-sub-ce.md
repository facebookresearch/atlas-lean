# The two weight-consistent forms agree to `O(1 / n)`

**The two weight-consistent forms agree to `O(1 / n)`** (Ramos-Onsins et al. 2023,
Section 2.2.1): for weight functions `w`, `w'` of bounded variation on `[0, 1]` with
`∫₀¹ w = ∫₀¹ w' = 1`, the normalized weights of `w`, `w'`, multiplied by `n`, and the centred
weights of `w - w'` differ by at most `C / n` for `n ≥ N` and `1 ≤ i ≤ n - 1`, for some `C` and
`N`. The factor `n` does not change the test (`linearNeutralityTest_const_mul`).
