# Relative rounding errors of blown-up element masses

For a blow-up factor `b` and element
masses `a : Fin n → ℝ`, mass `j` is rounded up to the integer `⌈b a_j⌉`, and its relative rounding
error is `Δ_j = (⌈b a_j⌉ - b a_j) / a_j`, with Lean's convention `x / 0 = 0` for a zero mass.

## Sources

- S. Böcker, M. C. Letzel, Zs. Lipták, A. Pervukhin, "SIRIUS: decomposing isotope patterns for metabolite identification", Bioinformatics 25 (2009) 218–224, Section 3.1.
