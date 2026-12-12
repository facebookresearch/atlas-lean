# Marginalizing the labels gives the mixture likelihood

Let `D` be a dissimilarity,
`x : Fin N → X` observed sequences and `θ` a parameter for `k` clusters. Then
`∑_z labelProb θ z * condLikelihood D x θ z = likelihood D x θ`, the sum over all label vectors
`z : Fin N → Fin k`.

## Sources

- X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1 ("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725.
