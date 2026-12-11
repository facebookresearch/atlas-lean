# Maximal relative rounding error of blown-up element masses

For a blow-up factor `b` and
element masses `a : Fin n → ℝ`, `Δ = ⨆ j, Δ_j` is the supremum, in `ℝ`, of the relative rounding
errors `Δ_j = relRoundingError b a j` of the masses, with Mathlib's convention that the supremum of
no reals (`n = 0`) is `0`.

## Sources

- S. Böcker, M. C. Letzel, Zs. Lipták, A. Pervukhin, "SIRIUS: decomposing isotope patterns for metabolite identification", Bioinformatics 25 (2009) 218–224, Section 3.1, which takes the maximum of the `Δ_j`.
