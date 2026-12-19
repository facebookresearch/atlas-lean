# Per-SNP effect variance for centered, unscaled genotypes

For SNP `k`, with allele frequency
$p_k$ and weight $w_k$, $\sigma_g^2 w_k / \bigl((\sum_l w_l) \cdot 2 p_k (1 - p_k)\bigr)$, the total
genetic variance component $\sigma_g^2$ (`σgSq`) times the normalized weight $w_k / \sum_l w_l$
times $[2 p_k (1 - p_k)]^{-1}$ (the $\alpha = -1$ convention). No hypothesis is imposed; with
$x / 0 = 0$ the value is $0$ when the total weight or $2 p_k (1 - p_k)$ is $0$. Used for frequencies
in $(0, 1)$ and nonnegative weights with positive total weight.

## Sources

- D. Speed, G. Hemani, M. R. Johnson, D. J. Balding, "Improved heritability estimation from genome-wide SNPs", AJHG 91 (2012), 1011–1021, https://doi.org/10.1016/j.ajhg.2012.10.010.
- L. M. Evans, R. Tahmasbi, S. I. Vrieze, et al., "Comparison of methods that use whole genome data to estimate the heritability and genetic architecture of complex traits", Nature Genetics 50 (2018), https://doi.org/10.1038/s41588-018-0108-x.
