# Joint law of a nanopore window and its structure and motif labels

A `WindowLaw X` is a
measure `ref` on the window space `X` and a function `dens : X → Fin 2 → Fin 2 → ℝ`, read as the
joint density `p(x, y, s) = dens x y s` of a window `x`, a structure label `y` and a motif label
`s` with respect to `ref` times counting measure on `Fin 2 × Fin 2`. Each label slice
`x ↦ dens x y s` is nonnegative, measurable and `ref`-integrable, and
`∑ y, ∑ s, ∫ x, dens x y s ∂ref = 1`.

## Sources

- M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1) (2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 3.
