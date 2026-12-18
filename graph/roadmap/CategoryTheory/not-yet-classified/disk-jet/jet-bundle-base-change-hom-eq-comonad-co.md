# Jet Bundle Base Change hom eq comonad Comparison

For a pullback square `h : IsPullback i η' η g`, the forward map of `jetBundleBaseChange h`
is `Adjunction.comonadComparison` of `ExponentiableMorphism.pullbackPushforwardAdj η`,
`ExponentiableMorphism.pullbackPushforwardAdj η'` and the square of left adjoints
`(DependentBeckChevalley.chosenPullbackSquare h.toCommSq).symm :
Over.pullback g ⋙ ChosenPullbacksAlong.pullback η' ≅
ChosenPullbacksAlong.pullback η ⋙ Over.pullback i`.
