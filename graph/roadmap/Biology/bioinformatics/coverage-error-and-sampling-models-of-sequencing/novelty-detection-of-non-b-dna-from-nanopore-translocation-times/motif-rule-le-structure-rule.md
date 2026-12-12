# The motif rule flags only windows that the structure rule flags

Let `ω ≥ 0` and let `x`
be a window with `(1 + c) p(x, y = 0, s = 1) < p(x, y = 0) / 2`, that is
`(1 + P.threshold ω) * P.dens x 0 1 < 1 / 2 * P.structDens 0 x`. Then
`P.motifRule ω x ≤ P.structureRule ω x`.

## Sources

- M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1) (2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1, Eqs. (3)–(4).
