# Map Module Obj Nat Iso

For strong monoidal `F,G : C ⥤ D` between braided Cartesian categories, `e : F ≅ G` and
`R : RingObjCat C`, the isomorphism
`F.mapModuleObj R ≅ G.mapModuleObj R ⋙ restrictScalars (e.hom.app R.X)` has forward carrier
`e.hom.app M.X` and inverse carrier `e.inv.app M.X` at `M`.
