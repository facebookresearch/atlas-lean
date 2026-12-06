# Uncurry lift comp

With only `X` and `Y` closed, uncurrying the enriched composite of
`f : A ⟶ [X, Y]` and `g : A ⟶ [Y, Z]` is the composite
`(uncurry f, snd X A) ≫ uncurry g`. The first family is applied first and
both evaluations retain the same parameter in `A`.
