# Star Pullback Iso Star hom app left snd

In a category with finite products and pullbacks, the canonical constant-object comparison
for `f : X ⟶ Y` satisfies
`((Over.starPullbackIsoStar f).hom.app A).left ≫ prod.snd =
pullback.fst ((Over.star Y).obj A).hom f ≫ prod.snd`.
The products, pullbacks and comparison are Mathlib's limit-chosen ones.
