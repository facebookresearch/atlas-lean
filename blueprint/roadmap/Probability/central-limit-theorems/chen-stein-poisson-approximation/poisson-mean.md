# Poisson expectation

`E h(Z)` for `Z` Poisson of mean `λ ≥ 0`, as the Bochner integral of
`h` against `ProbabilityTheory.poissonMeasure λ`: the ordinary, finite expectation when `h` is
integrable, and `0` otherwise, even when the expectation of a nonnegative `h` is `+∞` (for `λ = 1`
and `h(w) = e · w!` every term of the weighted sum is `1`). It is the series
`∑_w e^{-λ} λ^w / w! · h(w)`, read as `0` when not summable
(`ProbabilityTheory.integral_poissonMeasure`).
