# Likelihood of the sequences given the labels

For a dissimilarity `D`, observed sequences
`x : Fin N → X`, a parameter `θ = (π, σ², c)` for `k` clusters and a label vector
`z : Fin N → Fin k`, `condLikelihood D x θ z = ∏ᵢ f(x i; x (c (z i)), σ² (z i))` with
`f = kernel D`: each sequence is scored by the kernel of its labelled cluster.

## Sources

- X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1 ("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725.
