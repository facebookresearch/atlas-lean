# Kleisli Nat Iso

An invertible carrier comparison `e : F₁ ≅ F₂` whose forward map satisfies
`S.map (e.hom.app X) ≫ N.comparison.app X =
  M.comparison.app X ≫ e.hom.app (T.obj X)` for every `X : C` induces an isomorphism of
Kleisli transports. At `X`, its forward and inverse components are the pure Kleisli images
of `e.hom.app X.of` and `e.inv.app X.of`, respectively.
