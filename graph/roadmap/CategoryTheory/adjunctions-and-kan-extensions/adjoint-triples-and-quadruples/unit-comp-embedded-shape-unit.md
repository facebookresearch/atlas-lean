# Unit comp embedded Shape Unit

The unit `a.unit` of the monad of `a` followed by `embeddedShapeUnit a aR` is the unit of
the composite adjunction: `a.toMonad.η ≫ embeddedShapeUnit a aR = (a.comp aR).toMonad.η`.
