# Eq cokernel Desc

In `C` with zero morphisms, for zero-preserving `D : Cᵒᵖ ⥤ C` and natural `δ`, let
`f : X ⟶ Y`, `p : Y ⟶ Q` satisfy `wp : f ≫ p = 0`. If `hp` is a colimiting cokernel
cofork of `f.hom` with leg `p.hom`, and `hj` a limiting kernel fork of `f.adjoint` with
leg `p.adjoint`, then for `g : Y ⟶ Z` with `wg : f ≫ g = 0`, every `m : Q ⟶ Z`
satisfying `p ≫ m = g` equals `cokernelDesc f p wp hp hj g wg`.
