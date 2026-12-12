# Chosen Pullback Square inv app fst fst

For a commutative square `h` and `E : Over Y`, let
`q := ((chosenPullbackSquare h).inv.app E).left`. The inverse comparison satisfies
`q ≫ pullback.fst ((ChosenPullbacksAlong.pullback eta).obj E).hom i ≫
ChosenPullbacksAlong.fst E.hom eta =
ChosenPullbacksAlong.fst ((Over.pullback g).obj E).hom eta' ≫ pullback.fst E.hom g`.
The vertical pullbacks are selected by the caller and the horizontal ones are limit-chosen.
