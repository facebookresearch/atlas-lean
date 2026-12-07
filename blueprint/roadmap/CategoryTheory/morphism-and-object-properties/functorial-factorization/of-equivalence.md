# Of Equivalence

Use `Z := e.functor.mapArrow ⋙ data.Z ⋙ e.inverse`. At `f`, write `a := e.functor.mapArrow.obj
f`; the maps are `e.unitIso.hom.app f.left ≫ e.inverse.map (data.i.app a)` and `e.inverse.map
(data.p.app a) ≫ e.unitIso.inv.app f.right`.
