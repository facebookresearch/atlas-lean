# Conjugating an elliptic curve and its points by a field isomorphism

Let `σ : F ≃+* F'`
be an isomorphism of fields and `W` an elliptic curve over `F`, and let `W^σ = W.map σ` be the
curve obtained by applying `σ` to the coefficients of `W`. Then `W^σ` is an elliptic curve, its
`j`-invariant is `σ(j(W))`, and the group homomorphism `P ↦ P^σ` from the points of `W` over `F`
to those of `W^σ` over `F'`, sending `(x, y)` to `(σ x, σ y)` and the point at infinity to the
point at infinity (`WeierstrassCurve.mapPoint`), is bijective.
