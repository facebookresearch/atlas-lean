# Reference-based null hypothesis of differential abundance

For real vectors
`Q₁ Q₂ : ι → ℝ`, a finite set `I` of components and a component `i`, the null hypothesis at `i`
relative to `I` is
`Q₁ i / ∑ j ∈ I, Q₁ j = Q₂ i / ∑ j ∈ I, Q₂ j`, with Lean's division, where `x / 0 = 0`.

## Sources

- S. Wang, "Robust differential abundance test in compositional data", Biometrika 110 (2023), 169–185; preprint arXiv:2101.08765, Section 2.2, Eq. (5).
