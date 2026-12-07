# The population loss at the reconstruction score

For a reconstruction loss
`d : X → X → ℝ`, an encoder `F : X → Z`, a decoder `G : Z → X`, a weight `ω` and a margin
`δ ≠ 0`, `P.populationLoss ω δ (reconstructionScore d F G δ)` is the sum of
`∫ x, d x (G (F x)) * P.bDNADens x ∂P.ref` and
`ω * ∫ x, max 0 (δ - d x (G (F x))) * P.motifWindowDens x ∂P.ref`.

## Sources

- M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1) (2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Eq. (2) and Proposition 1.
