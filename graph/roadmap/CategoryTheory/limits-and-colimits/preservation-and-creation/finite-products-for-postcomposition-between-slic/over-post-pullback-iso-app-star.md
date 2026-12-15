# Over Post Pullback Iso app star

For finite-product-preserving `G` preserving pullbacks over `Y`, the canonical isomorphisms
for the image of a pulled-back constant object satisfy
`(overPostPullbackIso G f).app ((Over.star Y).obj A) ≪≫
(Over.pullback (G.map f)).mapIso ((overPostStarIso G Y).app A) ≪≫
(Over.starPullbackIsoStar (G.map f)).app (G.obj A) =
(Over.post G).mapIso ((Over.starPullbackIsoStar f).app A) ≪≫ (overPostStarIso G X).app A`.
The products and pullbacks are limit-chosen, and the equation includes the inverse maps.
