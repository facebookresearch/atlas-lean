# Posterior of the labels factorizes into responsibilities

Let `D` be a dissimilarity,
`x : Fin N → X` observed sequences, `θ` a parameter for `k` clusters and `z : Fin N → Fin k` a
label vector. Then `labelProb θ z * condLikelihood D x θ z / likelihood D x θ` is the product over
`i` of the responsibilities `posterior (joint D x) θ (x i) (z i)` (all quotients are read as `0`
when their denominator is `0`).

## Sources

- X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1 ("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725.
