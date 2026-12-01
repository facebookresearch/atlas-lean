# Hom arrows retain changing-object retracts

For enriched functors `F : A ⟶ B`, `G : C ⟶ D`, an arrow retract `h : RetractArrow F G` and
objects `x,y` of `A`, the arrow `F.map x y` is a retract of `G.map (h.i.left.obj x)
(h.i.left.obj y)` in simplicial sets.
