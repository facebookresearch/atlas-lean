# Weight of a sequence and a cluster label

For a dissimilarity `D`, observed sequences
`x : Fin N → X`, a parameter `θ = (π, σ², c)` for `k` clusters, a sequence `y` and a cluster `j`,
`joint D x θ y j = π j * f(y; x (c j), σ² j)` with `f = kernel D`: the weight of label `j` times
the kernel of `y` around the center sequence `x (c j)` with variance `σ² j`.

## Sources

- X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1 ("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725.
