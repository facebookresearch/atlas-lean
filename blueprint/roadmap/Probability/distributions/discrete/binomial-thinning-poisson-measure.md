# Binomial thinning of a Poisson law

For every rate `a ≥ 0` and every `b ∈ [0, 1]`, if
`y ~ Poisson(a)` and `ỹ ∣ y ~ Binomial(y, b)`, then `ỹ ~ Poisson(a b)`. The endpoint
probabilities and rate zero are included: `b = 0` or `a = 0` gives `Poisson(0)`, and `b = 1` gives
`Poisson(a)`.

## Sources

- D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21 (2020), 206 (PMC7245910), Lemma 1.
