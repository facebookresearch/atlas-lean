# Conjugating points by a field isomorphism is surjective

For a Weierstrass curve `W` over
a field `F` and a field isomorphism `σ : F ≃+* F'`, every nonsingular point of `W^σ = W.map σ`
over `F'` is `P^σ` for a nonsingular point `P` of `W` over `F` (`WeierstrassCurve.mapPoint`): the
point at infinity is the image of the point at infinity, and `(x, y)` is the image of
`(σ⁻¹ x, σ⁻¹ y)`.
