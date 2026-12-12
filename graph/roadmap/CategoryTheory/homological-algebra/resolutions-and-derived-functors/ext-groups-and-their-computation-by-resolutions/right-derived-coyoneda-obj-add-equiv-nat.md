# Right Derived Coyoneda Obj Add Equiv naturality

Let `C` be abelian with hom-set universe `v`, category-wide injective resolutions,
and Ext in universe `v`; its object universe is independent of `v`. Let `X,Y,Y′ : C`,
let `I` be an injective resolution of `Y`, and let `I′` be an injective resolution of `Y′`.
For `g : Y → Y′`, let `φ : I → I′` be a resolution morphism over `g`, so that
`I.ι ≫ φ.hom = (CochainComplex.single₀ C).map g ≫ I′.ι`.

For `n : ℕ` and an element `a` of `Rⁿ Hom_C(X,-)(Y)`, the additive comparison for `I′`
sends the derived coefficient image of `a` to the comparison for `I` followed by
postcomposition with `Ext.mk₀ g`. Thus it gives the equality in `Extⁿ(X,Y′)` stated
below. Both supplied resolutions and the morphism over `g` are part of the data.
