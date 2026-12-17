# Thinning probabilities

**Thinning probabilities** (Gerard 2020, Procedure 1, step 5). For finitely many samples
(`N` finite, which gives `Q ≤ 0` by `thinningExponent_nonpos`) and a `G × N` matrix `Λ` with row
maxima `e = rowMax Λ` and thinning exponents `Q = Λ - e 1_Nᵀ`, the probability
`2 ^ q g n = 2 ^ (Λ g n - e g)` in `[0, 1]` with which each read of gene `g` in sample `n` is
kept.
