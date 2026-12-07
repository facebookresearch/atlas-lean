# Forms on the overlap with the defining identities of the invariant differential

Let `W` be
a Weierstrass curve over a field `F` with discriminant `Δ_W ≠ 0`, let `S = B_W[1 / w]` be the
overlap of its two charts, and read `x = z / w` and `y = 1 / w` in `S` through the chart isomorphism
(`WeierstrassCurve.affineToOverlap`). Let `P = 2 y + a₁ x + a₃`, `Q = 3 x² + 2 a₂ x + a₄ - a₁ y`,
`h_z = ∂h / ∂z` and `h_w = ∂h / ∂w` for `h = w + a₁ z w + a₃ w² - z³ - a₂ z² w - a₄ z w² - a₆ w³`.
If `θ ∈ Ω¹_{S/F}` satisfies `P θ = dx` and `Q θ = dy`, then `h_w θ = -dz` and `h_z θ = dw`.

By `existsUnique_invariantDifferential_atInfinity` there is exactly one such `θ`. This is the
overlap calculation toward the planned statement `h_w ω_W = -dz`, `h_z ω_W = dw` for the invariant
differential `ω_W` of the affine chart: the theorem does not map a form on `A_W` to `S`, and it does
not state the identity `ω_W = -dz / h_w` on `(B_W)_{w h_w}`. The basis `dz` of `Ω¹` of
`(B_W)_{h_w}` is `WeierstrassCurve.basisAwayPartialW`.

Motivation: J. S. Milne, *Elliptic Curves*, second edition, World Scientific, 2021, author's version
<https://jmilne.org/math/Books/EC2.pdf>, Chapter V, §6, p. 211, for `y² = x³ + a x + b` over `ℂ`:
`ω = dx / 2y` is holomorphic on the affine curve, and "One can check that it also holomorphic at
the point at infinity". Milne leaves that check to the reader; this theorem is an algebraic form
of the calculation on the overlap.
