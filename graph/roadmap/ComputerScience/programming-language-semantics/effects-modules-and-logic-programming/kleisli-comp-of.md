# Composition in the Kleisli category of a triple

The underlying arrow in `C` of a
composite `f ≫ g` in `Kleisli T.toMonad` is the underlying arrow of `f` followed by the
extension of the underlying arrow of `g`, as in Moggi, *Notions of computation and monads*,
Definition 1.3.
