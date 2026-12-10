# Prior on the center sequences

For `N` observed sequences and `k` clusters,
`centerPrior N k` is the counting measure on the injective maps `c : Fin k → Fin N` scaled by
`(N (N - 1) ⋯ (N - k + 1))⁻¹ = (N.descFactorial k)⁻¹`, computed in `[0, ∞]`: centers drawn from the
observed sequences without replacement, uniformly.

## Sources

- X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1 ("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725.
