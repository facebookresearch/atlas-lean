# Hinge risk of the likelihood-ratio rule

Let `ρ` be a measure on `Ω`, let
`f₀ f₁ : Ω → ℝ` be measurable and `ρ`-integrable, and let `ω` and `δ` be reals with `δ ≥ 0`.
Then the hinge risk of `likelihoodRatioRule f₀ f₁ ω` is `δ * ∫ x, min (f₀ x) (ω * f₁ x) ∂ρ`.

## Sources

- M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1) (2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1.
