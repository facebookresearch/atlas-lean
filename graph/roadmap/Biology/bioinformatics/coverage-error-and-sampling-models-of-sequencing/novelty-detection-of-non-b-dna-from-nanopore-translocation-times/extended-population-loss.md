# Population discriminative loss in `(0, ∞)`

For a weight `ω`, a margin `δ` and a score
`K : X → ℝ`, `P.extendedPopulationLoss ω δ K` is `J(K)` with each expectation taken in `[0, ∞]`:
the sum of `∫⁻ x, ENNReal.ofReal (δ * K x * P.bDNADens x) ∂P.ref` and
`ENNReal.ofReal ω * ∫⁻ x, ENNReal.ofReal (max 0 (δ - δ * K x) * P.motifWindowDens x) ∂P.ref`.
This reading holds for `ω ≥ 0`, `δ ≥ 0` and `K ≥ 0`, as `ENNReal.ofReal` sends a negative value
to `0`, for instance the factor `ω` of the hinge term when `ω < 0`.
For `ω ≥ 0`, `δ > 0`, `p(y = 0, s = 0) > 0` and an almost everywhere measurable, almost
everywhere nonnegative score `K`, it is `P.populationLoss ω δ K` when `x ↦ K x * P.dens x 0 0` is
integrable (`extendedPopulationLoss_eq_ofReal`), and `∞` otherwise
(`extendedPopulationLoss_eq_top`), where the first Bochner integral of `P.populationLoss ω δ K`,
`∫ x, δ * K x * P.bDNADens x ∂P.ref`, is `0`.

## Sources

- M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1) (2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1 (the functional `J`).
