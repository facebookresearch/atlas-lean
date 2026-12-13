# Galois Points Over

The nonsingular points (including the point at infinity) of the Weierstrass curve `W` over `K`
with coordinates in `AlgebraicClosure L`, for a field extension `L` of `K`, as an object of
`TopRep ℤ (Field.absoluteGaloisGroup L)`: the object
`W.toAffine.pointsTopRep (AlgebraicClosure L)` of `TopRep ℤ Gal(AlgebraicClosure L/K)`, with the
discrete topology, restricted along `AlgEquiv.restrictScalarsHom K`, so that
`σ : Field.absoluteGaloisGroup L` acts by applying `σ` to the coordinates.
