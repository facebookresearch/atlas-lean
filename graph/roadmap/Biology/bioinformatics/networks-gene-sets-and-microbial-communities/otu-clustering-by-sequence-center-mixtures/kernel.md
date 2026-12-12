# Distance-based Gaussian kernel

For a dissimilarity `D : X → X → ℝ` on sequences, a
variance `s` and sequences `x` and `c`, the kernel is
`kernel D s x c = gaussianPDFReal 0 s (D x c)`, the density at `D(x, c)` of the centered normal law
with variance `s`. For `s > 0` this is `(2 π s)^(-1/2) exp (-D(x, c) ^ 2 / (2 s))`. The variance is
read through `Real.toNNReal`, so a variance `s ≤ 0` gives the kernel `0`.

## Sources

- X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1 ("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725.
