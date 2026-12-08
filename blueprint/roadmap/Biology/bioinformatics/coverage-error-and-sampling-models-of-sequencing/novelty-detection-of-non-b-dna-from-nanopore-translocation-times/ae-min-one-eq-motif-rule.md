# Minimizers of the population loss agree with the motif rule off ties

Let `ω` and `δ` be
reals with `δ > 0`, and suppose `p(y = 0, s = 0) = P.labelProb 0 0 > 0`. Let `K : X → ℝ` be
`P.ref`-almost everywhere measurable with `K ≥ 0` `P.ref`-almost everywhere and
`x ↦ K x * P.dens x 0 0` integrable. If
`P.populationLoss ω δ K ≤ P.populationLoss ω δ (P.motifRule ω)`, then for `P.ref`-almost every
window `x` with `P.threshold ω * P.motifDens x ≠ P.dens x 0 0`, `min (K x) 1 = P.motifRule ω x`.

Derived here, not the source's: Proposition 1 of M. Hosseini, A. Palmer, W. Manka,
P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical
modelling of nanopore sequencing translocation times reveals latent non-B DNA structures",
Bioinformatics 39 (Suppl. 1) (2023), i242–i251, doi:10.1093/bioinformatics/btad220, writes
`K⋆ = argmin_K J(K)`, a unique minimizer, which fails: at a tie
`c p(x, s = 1) = p(x, y = 0, s = 0)` every value `K(x) ∈ [0, 1]` minimizes, and where
`p(x, y = 0, s = 0) = 0 < p(x, s = 1)` every value `K(x) ≥ 1` does.
