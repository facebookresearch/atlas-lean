# Likelihood-ratio optimality of the discriminative reconstruction loss

Let `ω` and `δ` be
reals with `ω ≥ 0` and `δ > 0`, and suppose `p(y = 0, s = 0) = P.labelProb 0 0 > 0`. Then:

* the motif rule `K⋆ = P.motifRule ω` minimizes `J`, with its expectations taken in `[0, ∞]`
  (`P.extendedPopulationLoss ω δ`), over every `P.ref`-almost everywhere measurable score
  `K : X → ℝ` with `K ≥ 0` `P.ref`-almost everywhere:
  `P.extendedPopulationLoss ω δ (P.motifRule ω) ≤ P.extendedPopulationLoss ω δ K`;
* every window `x` with `(1 + c) p(x, y = 0, s = 1) < p(x, y = 0) / 2`, that is
  `(1 + P.threshold ω) * P.dens x 0 1 < 1 / 2 * P.structDens 0 x`, has
  `P.motifRule ω x ≤ P.structureRule ω x`.

## Sources

- M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1) (2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1, Eqs. (3)–(4).
