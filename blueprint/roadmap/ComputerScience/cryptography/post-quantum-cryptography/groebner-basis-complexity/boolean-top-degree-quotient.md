# Boolean Top Degree Quotient

The quotient `𝔽₂[x₀, …, xₙ₋₁] ⧸ ⟨x₀², …, xₙ₋₁²⟩`, namely
`MvPolynomial (Fin n) (ZMod 2) ⧸ (booleanTopDegreeIdeal n).toIdeal`, the ring `B` of
Bardet–Faugère–Salvy–Spaenlehauer. Its variables square to zero, which differs from
Mathlib's `BooleanRing` condition `x ^ 2 = x`. Its degree-`e` piece is
`quotientPiece (booleanTopDegreeIdeal n) e`.
