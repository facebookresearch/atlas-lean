# Discriminative goodness-of-fit autoencoder loss

For a reconstruction loss
`d : X → X → ℝ`, an encoder `F : X → Z`, a decoder `G : Z → X`, a weight `ω`, a margin `δ`, a
signed regularization coefficient `r`, a goodness-of-fit statistic `T : (Fin nB → Z) → ℝ`,
B-DNA windows `xB : Fin nB → X` and motif windows `zN : Fin nN → X`,
`discriminativeLoss d F G ω δ r T xB zN` is the sum of
`(1 / nB) * ∑ i, d (xB i) (G (F (xB i)))`,
`ω / nN * ∑ i, max 0 (δ - d (zN i) (G (F (zN i))))` and
`r * T (fun i => F (xB i))`.

The term `± λ T` of the source is `r * T` with `r = λ` or `r = -λ`. A sample size `0` gives
`1 / 0 = 0` and `ω / 0 = 0`.

## Sources

- M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1) (2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Eq. (2).
