# Moran's one-step bound from below

For `0 < γ < 1`, `ρ = e^{-2(1-γ)}` and an interior
state `0 < i < N` with `i / (i + (N - i) γ) ≤ ξ i ≤ 1`, the binomial chain satisfies
`∑_j P(i, j) ρ^j ≤ ρ^i`, that is `E[ρ^{X'} | X = i] ≤ ρ^i`.

## Sources

- T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, J. Math. Biol. 76 (2018), 1–35, Lemma 1(a), (c), with Eq. (17); derived here from the generating function (`MathlibExt.Probability.BinomialChain.sum_matrix_mul_pow`) and Moran's lower inequality (`MathlibExt.Probability.BinomialChain.moran_lower_ineq`) at `u = i / N`.
