# Binomial thinning of a negative binomial mixture

Let `y` have the mixture law
`∑ i, w i • NB(θ i, μ i)` over any index type (finite or countable for a mixture law), with
weights `w i ∈ [0, ∞]` (summing to `1` for a probability mixture), sizes `θ i > 0` and means
`μ i ≥ 0`, and let `ỹ ∣ y ~ Binomial(y, b)` with `b ∈ [0, 1]`. Then `ỹ` has the mixture law
`∑ i, w i • NB(θ i, b μ i)`: the weights and sizes are unchanged and the thinning multiplies the
mean of every component by `b`.

## Sources

- D. Gerard, Data-based RNA-seq simulations by binomial thinning, BMC Bioinformatics 21 (2020), 206 (PMC7245910); after Lemma 1 the main text places its generalization to mixtures of negative binomial distributions in Additional file 1, Section S1.2.
