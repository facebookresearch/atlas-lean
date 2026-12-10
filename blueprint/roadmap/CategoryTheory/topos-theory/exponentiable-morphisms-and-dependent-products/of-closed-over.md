# Of Closed Over

Let `f : A ⟶ B` have a chosen pullback functor, let `Over B` carry any Cartesian structure
for which `Over.mk f` is closed, and choose a pullback along
`curryRightUnitorHom (Over.mk f)`. Then
`(Over.mk f).iteratedSliceBackward ⋙ Over.sections (Over.mk f)` is right adjoint to the chosen
pullback along `f`, so it is a dependent product along `f`.
