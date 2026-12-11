# The motif rule minimizes the population loss

Let `ω` and `δ` be reals with `δ ≥ 0`,
and suppose `p(y = 0, s = 0) = P.labelProb 0 0 > 0`. For every `P.ref`-almost everywhere
measurable score `K : X → ℝ` with `K ≥ 0` `P.ref`-almost everywhere and
`x ↦ K x * P.dens x 0 0` integrable,
`P.populationLoss ω δ (P.motifRule ω) ≤ P.populationLoss ω δ K`. For a score with
`x ↦ K x * P.dens x 0 0` not integrable, the first Bochner integral of `P.populationLoss ω δ K`,
`∫ x, δ * K x * P.bDNADens x ∂P.ref`, is `0`; `likelihoodRatio_optimality` covers every score
with `P.extendedPopulationLoss`.

## Sources

- M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1) (2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1, Eq. (3).
