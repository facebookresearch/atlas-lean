# The star is an isometry

For `vol` normalised by `vol ω = 1` on the top wedge `ω` of an
orthonormal basis `b` (indexed by any finite linearly ordered type) and Mathlib's Hodge star
`⋆ = exteriorPower.hodgeStar (innerₗ V) h vol hkl` (for any proof `h` of bijectivity),
`⟪⋆x, ⋆y⟫ = ⟪x, y⟫` for `x, y` of degree `k`. This is one of the two properties left as a TODO in
Mathlib's `exteriorPower.hodgeStar`, here in this Euclidean case (whose normalisation implies
`Δ = 1`).
