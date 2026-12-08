# Likelihood of the pairwise samples

For a measurement graph `G` on a finite vertex type,
a rate `λ ≥ 0`, an error rate `θ ∈ [0, 1]`, labels `X` and samples `y`, the probability of `y`
is the product over the edges `e` of the probabilities of the samples `(y e).toList` of each
edge under `poissonSamples λ (noisyBit θ (edgeParity X e))`.

## Sources

- Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016; arXiv:1602.03828, Section 2.1, equations (1)–(2).
