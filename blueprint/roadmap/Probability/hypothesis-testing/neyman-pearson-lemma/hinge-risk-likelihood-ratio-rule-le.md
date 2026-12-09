# The likelihood-ratio rule minimizes the hinge risk

Let `ρ` be a measure on `Ω`, let
`f₀ f₁ : Ω → ℝ` be measurable and `ρ`-integrable with `f₀ ≥ 0` `ρ`-almost everywhere, and let
`ω` and `δ` be reals with `δ ≥ 0`. For every `ρ`-almost everywhere measurable `K : Ω → ℝ` with
`K ≥ 0` `ρ`-almost everywhere and `x ↦ K x * f₀ x` integrable,
`hingeRisk ρ f₀ f₁ ω δ (likelihoodRatioRule f₀ f₁ ω) ≤ hingeRisk ρ f₀ f₁ ω δ K`.

## Sources

- M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1) (2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1, Eq. (3).
