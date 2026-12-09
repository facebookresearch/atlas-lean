# Tate Shafarevich eq of injective

Let `W` be a Weierstrass curve over `K` and `f` a family of field extensions of `K`. If for
every `v` the map `H¹(G_{f v}, W(AlgebraicClosure K)) → H¹(G_{f v}, W(AlgebraicClosure (f v)))`
induced by the comparison of points `W.galoisPointsLocalMap (f v)` is injective, then the
Tate-Shafarevich group `W.tateShafarevich f` with local coefficients `W(AlgebraicClosure (f v))`
equals Mathlib's `ContinuousCohomology.tateShafarevich f W.galoisPoints 1`.

For a number field `K` and a finite place `v` of `K`, with `f v = K_v` the completion and `W` an
elliptic curve, the injectivity at `v` comes from Milne, *Arithmetic Duality Theorems*, 2nd ed.,
Chapter I, Remark 3.10 (a), pp. 47–48: for an abelian variety `A` over the field of fractions of an
excellent henselian discrete valuation ring with finite residue field, the map from `H¹` of that
field with coefficients in `A` to `H¹` of its completion is an isomorphism. The remark applies to
the henselization `K_v^h` of `K` at `v`, which is the algebraic closure of `K` in `K_v` and has
completion `K_v`. The map in the hypothesis is induced by the restriction to `G_{K_v}` along
`Field.absoluteGaloisGroup.map (algebraMap K K_v)`, which identifies `G_{K_v}` with
`Gal(AlgebraicClosure K/K_v^h)`, so it is the map `H¹(K_v^h, W) → H¹(K_v, W)` of the remark.
