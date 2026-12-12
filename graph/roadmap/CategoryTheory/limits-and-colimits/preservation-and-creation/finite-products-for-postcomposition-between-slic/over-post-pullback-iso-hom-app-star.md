# Over Post Pullback Iso hom app star

For finite-product-preserving `G` preserving pullbacks over `Y`, the two maps between
the image of the pulled-back constant object and the constant object over `G.obj X` agree:
`(overPostPullbackIso G f).hom.app ((Over.star Y).obj A) ≫
(Over.pullback (G.map f)).map ((overPostStarIso G Y).hom.app A) ≫
(Over.starPullbackIsoStar (G.map f)).hom.app (G.obj A) =
(Over.post G).map ((Over.starPullbackIsoStar f).hom.app A) ≫
(overPostStarIso G X).hom.app A`.
All products and pullbacks in these canonical constant-object comparisons are limit-chosen.
