# Mixed Distributive Law

For an invertibly copointed endofunctor `D` with counit isomorphism `e = D.counitIso` and a
monad `T`, the mixed distributive law of `T` over `D.toComonad` whose natural transformation is
`(D.interchangeIso T.toFunctor).hom`, with components `T e_X ≫ e⁻¹_{T X} : T (D X) ⟶ D (T X)`.
