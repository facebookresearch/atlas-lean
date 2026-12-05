# Chosen Pullback Square comp inv app

For horizontally composable commutative squares `si,sj` and `E : Over Y`,
the inverse selected-square comparisons satisfy
`(chosenPullbackSquare (sj.horiz_comp si)).inv.app E ≫
(Over.pullbackComp j i).hom.app ((ChosenPullbacksAlong.pullback eta).obj E) =
(ChosenPullbacksAlong.pullback eta'').map ((Over.pullbackComp h g).hom.app E) ≫
(chosenPullbackSquare sj).inv.app ((Over.pullback g).obj E) ≫
(Over.pullback j).map ((chosenPullbackSquare si).inv.app E)`.
Vertical pullbacks are selected; horizontal pullbacks and their compositors are limit-chosen.
