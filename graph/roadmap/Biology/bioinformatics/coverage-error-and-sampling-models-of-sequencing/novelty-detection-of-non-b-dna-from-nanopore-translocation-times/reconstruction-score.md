# Reconstruction score of a window

For a reconstruction loss `d : X → X → ℝ`, an encoder
`F : X → Z`, a decoder `G : Z → X`, a margin `δ` and a window `x`,
`reconstructionScore d F G δ x = δ⁻¹ * d x (G (F x))` (`0` when `δ = 0`, by `0⁻¹ = 0`).

## Sources

- M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1) (2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1 (the score `K`).
