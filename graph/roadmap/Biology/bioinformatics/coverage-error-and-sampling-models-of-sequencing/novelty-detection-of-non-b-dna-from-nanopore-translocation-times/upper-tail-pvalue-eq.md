# Upper-tail p-value as a fraction of larger statistics

For a statistic `S : X → ℝ`,
held-out windows `ref : Fin n → X` with `n > 0` and a window `z`, `upperTailPValue S ref z` is
the number of `j` with `S z < S (ref j)` divided by `n`.

## Sources

- M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1) (2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2.1, Eq. (5) and the text after it.
