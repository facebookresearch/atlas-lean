# The differentials of the chart coordinates on the overlap

Let `W` be a Weierstrass curve
over a field `F`, let `S = B_W[1 / w]` be the overlap of its two charts, and read
`x = z / w` and `y = 1 / w` in `S` through the chart isomorphism
(`WeierstrassCurve.affineToOverlap`). Let `P = 2 y + a₁ x + a₃`,
`Q = 3 x² + 2 a₂ x + a₄ - a₁ y`, `h_z = ∂h / ∂z` and `h_w = ∂h / ∂w` for
`h = w + a₁ z w + a₃ w² - z³ - a₂ z² w - a₄ z w² - a₆ w³`. Then in the module `Ω¹_{S/F}` of Kähler
differentials,
`h_w dx = -P dz`, `h_w dy = -Q dz`, `h_z dx = P dw` and `h_z dy = Q dw`.

No hypothesis on the discriminant is needed. These identities are the overlap calculation toward
the planned statement that the invariant differential `ω_W` satisfies `h_w ω_W = -dz` and
`h_z ω_W = dw`.
