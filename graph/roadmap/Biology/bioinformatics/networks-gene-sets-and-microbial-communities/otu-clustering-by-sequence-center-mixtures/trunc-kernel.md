# Kernel cut off at distance 15

For a dissimilarity `D : X → X → ℝ` (in percent), a variance
`s` and sequences `x` and `c`, `truncKernel D s x c` is `kernel D s x c` when `D(x, c) < 15` and
`0` when `D(x, c) ≥ 15`.

## Sources

- X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.6 ("Computation"), first operation, doi:10.1093/bioinformatics/btq725.
