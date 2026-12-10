# Map Comp' naturality both

For prescribed composites `hs : f ≫ g = p` and `hs' : f' ≫ g' = p'`,
`P.map₂ (eqToHom hs.symm ≫ ((alpha ▷ g) ≫ (f' ◁ beta)) ≫ eqToHom hs') ≫
(P.mapComp' f' g' p' hs').hom` equals
`(P.mapComp' f g p hs).hom ≫ (P.map₂ alpha ▷ P.map g) ≫ (P.map f' ◁ P.map₂ beta)`.
