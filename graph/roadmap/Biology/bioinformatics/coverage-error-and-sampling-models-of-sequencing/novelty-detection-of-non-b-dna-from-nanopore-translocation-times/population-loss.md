# Population discriminative loss

For a weight `ω`, a margin `δ` and a score
`K : X → ℝ`, `P.populationLoss ω δ K = J(K)` is
`hingeRisk P.ref P.bDNADens P.motifWindowDens ω δ K`, the sum of
`∫ x, δ * K x * P.bDNADens x ∂P.ref` and
`ω * ∫ x, max 0 (δ - δ * K x) * P.motifWindowDens x ∂P.ref`.

## Sources

- M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1) (2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1 (the functional `J`).
