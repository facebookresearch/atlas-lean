# Tate Shafarevich

The Tate-Shafarevich group of the Weierstrass curve `W` over `K` relative to a family
`f : V → Type u` of field extensions of `K`, with local coefficients in the nonsingular points over
the algebraic closures `AlgebraicClosure (f v)`: the classes in `H¹(G_K, W(AlgebraicClosure K))`,
for `G_K = Field.absoluteGaloisGroup K`, whose image in `H¹(G_{f v}, W(AlgebraicClosure (f v)))`
vanishes for every `v`, the map being induced by
`Field.absoluteGaloisGroup.map (algebraMap K (f v))` and by the comparison of points
`W.galoisPointsLocalMap (f v)`. It is the Tate-Shafarevich group
`ContinuousCohomology.tateShafarevichAlong` along these maps. For an elliptic curve over a number
field `K`, taking `f` to be the completions at all finite and infinite places gives the classical
Tate-Shafarevich group `Ш(K, W)`. When `K` and every `f v` are perfect, the algebraic closures
are separable closures, so the coefficient modules are the separable points.
