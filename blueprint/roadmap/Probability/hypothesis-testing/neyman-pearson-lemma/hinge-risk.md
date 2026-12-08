# Hinge risk of a score

For a measure `ρ` on `Ω`, functions `f₀ f₁ K : Ω → ℝ` and reals
`ω` and `δ`, `hingeRisk ρ f₀ f₁ ω δ K` is

`∫ x, δ * K x * f₀ x ∂ρ + ω * ∫ x, max 0 (δ - δ * K x) * f₁ x ∂ρ`.

Both integrals are Bochner integrals, so a non-integrable integrand contributes `0`.

## Sources

- M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1) (2023), i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1 (the functional `J`).
