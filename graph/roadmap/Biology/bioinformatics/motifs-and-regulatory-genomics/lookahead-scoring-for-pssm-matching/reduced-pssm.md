# Alphabet-reduced PSSM

For a PSSM `M` of length `m` over a finite alphabet `α` and a
surjective alphabet map `Φ : α → β`, the transformed PSSM `M̲ : [0, m - 1] × β → ℝ` is
`M̲(i, b) = max {M(i, a) | Φ(a) = b}`, the maximum over the character class `Φ⁻¹(b)`.

## Sources

- M. Beckstette, R. Homann, R. Giegerich and S. Kurtz, *Fast index based algorithms and software for matching position specific scoring matrices*, BMC Bioinformatics 7 (2006), 389, Definition 2, Eq. (3), <https://doi.org/10.1186/1471-2105-7-389>.
