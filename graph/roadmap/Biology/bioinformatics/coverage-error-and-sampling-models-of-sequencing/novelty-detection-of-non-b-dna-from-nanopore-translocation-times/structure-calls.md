# Structure calls among motif windows

For a level `α`, a p-value map `pv : X → ℝ` and
motif windows `zN : Fin m → X`, `structureCalls α pv zN` is the set of indices rejected by the
Benjamini–Hochberg procedure at level `α` applied to the p-values `pv (zN i)`, that is
`bhRejections α (fun i => pv (zN i))`.

## Sources

- M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1) (2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2.1; Y. Benjamini and Y. Hochberg, "Controlling the false discovery rate: a practical and powerful approach to multiple testing", J. R. Statist. Soc. B 57 (1995), 289–300.
