# Kleisli Functor

Transport a Kleisli object `X` to `F.obj X.of` and an arrow `f` to
`F.map f.of ≫ M.comparisonIso.inv.app Y.of`, where `Y` is the arrow's target.
