# Galois Points Local Map

The comparison of the nonsingular points of the Weierstrass curve `W` over
`AlgebraicClosure K` with its nonsingular points over `AlgebraicClosure L`, for a field extension
`L` of `K`: the map `P ↦ Point.map (Field.absoluteGaloisGroup.algebraicClosureAlgHom K L) P`, as a
morphism in `TopRep ℤ (Field.absoluteGaloisGroup L)` from the restriction of `W.galoisPoints` along
`Field.absoluteGaloisGroup.map (algebraMap K L)` to `W.galoisPointsOver L`.
