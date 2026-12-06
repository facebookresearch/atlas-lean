# Chosen Pullback over hom ext

Equality of maps into a chosen pullback is determined by the whole canonical first
projection: for `a b : S ⟶ (ChosenPullbacksAlong.pullback eta).obj E` in `Over X`,
`a.left ≫ ChosenPullbacksAlong.fst E.hom eta =
b.left ≫ ChosenPullbacksAlong.fst E.hom eta` implies `a = b`.
The pullback along `eta` is selected.
