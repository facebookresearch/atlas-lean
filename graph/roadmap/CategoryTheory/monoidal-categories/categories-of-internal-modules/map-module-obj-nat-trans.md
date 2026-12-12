# Map Module Obj Nat Trans

For strong monoidal `F,G : C ⥤ D` between braided Cartesian categories, `α : F ⟶ G` and
`R : RingObjCat C`, the transformation
`F.mapModuleObj R ⟶ G.mapModuleObj R ⋙ restrictScalars (α.app R.X)` has carrier component
`α.app M.X` at `M`.
