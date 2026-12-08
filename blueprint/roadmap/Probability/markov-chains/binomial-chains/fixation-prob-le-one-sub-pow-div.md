# Moran's upper bound for the fixation probability

Let `ξ` make the binomial chain on
`{0, …, N}` absorbing (`MathlibExt.Probability.BinomialChain.IsAbsorbing`), let `0 < α < 1`, and
suppose `ξ i ≤ i / (i + (N - i) α)` at every interior state `0 < i < N`: the chain selects for the
first type at most as strongly as the Wright–Fisher chain with constant fitness ratio `α`. Then
with `θ = e^{-2(1-α)/α}`, `fixationProb N ξ i ≤ (1 - θ^i) / (1 - θ^N)` for every state `i`.

## Sources

- T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, J. Math. Biol. 76 (2018), 1–35, Theorem 4 (upper bound), proved there by optional stopping; derived here without optional stopping, by comparing the superharmonic function `(1 - θ^j) / (1 - θ^N)` with the fixation probability (`Matrix.sum_limUnder_pow_apply_mul_le_of_superharmonic`).
