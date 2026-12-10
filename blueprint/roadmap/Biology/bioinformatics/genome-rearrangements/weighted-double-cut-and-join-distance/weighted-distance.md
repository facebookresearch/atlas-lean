# Weighted rearrangement distance in a weighted inversion system

For a finite set `S` of
rearrangements of `n` positions with weights `ω : S → ℝ`, the weighted distance between genomes
`π₁` and `π₂` is the weighted length of `π₂ π₁⁻¹` composed from left to right, that is of
`π₁⁻¹ * π₂` in Mathlib's convention for `Equiv.Perm`. Through the weighted length it is `0` when
no word over `S` has that product, or when the total weights of such words are unbounded below.

## Sources

- S. Bhatia, A. Egri-Nagy, S. Serdoz, C. E. Praeger, V. Gebhardt and A. Francis, "A path-deformation framework for determining weighted genome rearrangement distance", arXiv:2008.05560 (2020), Section 2, where the distance between genomes `π₁` and `π₂` is the length of `π₂ π₁⁻¹`, and Definition 2.1.
