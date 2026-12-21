# Reduced Formally Etale

If `L` is fully faithful, the morphisms `f : X ⟶ Y` of `R` whose naturality square for
`φ = q.leftTriple.leftToRight : L ⟶ I` is a pullback, `IsPullback (L.map f) (φ.app X) (φ.app Y)
(I.map f)`, where `φ.app X = q.adj₂.unit.app (L.obj X) ≫ inv (I.map (q.adj₁.unit.app X))`.
