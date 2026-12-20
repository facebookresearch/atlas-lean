# Disk Bundle Base Change

For a pullback square `h : IsPullback i η' η g`, the isomorphism
`diskBundle η ⋙ Over.pullback i ≅ Over.pullback i ⋙ diskBundle η'`. It whiskers
`DependentBeckChevalley.chosenPullbackSquare h.toCommSq` by `Over.map η` and
`DependentBeckChevalley.leftBC h.flip : Over.map η ⋙ Over.pullback g ≅ Over.pullback i ⋙
Over.map η'` by `ChosenPullbacksAlong.pullback η'`; the pullbacks along `i` and `g` are
Mathlib's limit-chosen ones.
