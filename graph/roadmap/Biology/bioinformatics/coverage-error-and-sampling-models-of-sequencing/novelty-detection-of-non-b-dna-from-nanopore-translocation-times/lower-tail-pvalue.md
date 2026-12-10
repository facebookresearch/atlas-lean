# Lower-tail empirical p-value

For a statistic `S : X → ℝ`, held-out B-DNA windows
`ref : Fin n → X` and a window `z`, `lowerTailPValue S ref z` is the empirical distribution
function of the held-out statistics at `S z`,
`ProbabilityTheory.empCDF (fun j => S (ref j)) (S z) = #{j | S (ref j) ≤ S z} / n` (`0` when
`n = 0`).

## Sources

- M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1) (2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2.1, Eq. (5).
