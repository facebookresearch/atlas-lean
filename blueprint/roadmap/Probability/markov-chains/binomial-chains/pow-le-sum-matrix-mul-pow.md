# Moran's one-step bound from above

For `0 < α < 1`, `θ = e^{-2(1-α)/α}` and an interior
state `0 < i < N` with `ξ i ≤ i / (i + (N - i) α)`, the binomial chain satisfies
`θ^i ≤ ∑_j P(i, j) θ^j`, that is `θ^i ≤ E[θ^{X'} | X = i]`.

## Sources

- T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, J. Math. Biol. 76 (2018), 1–35, Lemma 1(b), (c), with Eq. (17); derived here from the generating function (`MathlibExt.Probability.BinomialChain.sum_matrix_mul_pow`) and Moran's upper inequality (`MathlibExt.Probability.BinomialChain.moran_upper_ineq`) at `u = i / N`.
