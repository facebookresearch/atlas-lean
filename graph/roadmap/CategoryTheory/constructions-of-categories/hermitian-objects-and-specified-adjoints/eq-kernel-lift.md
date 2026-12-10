# Eq kernel Lift

In `C` with zero morphisms, for zero-preserving `D : Cᵒᵖ ⥤ C` and natural `δ`, let
`k : K ⟶ X`, `f : X ⟶ Y` satisfy `w : k ≫ f = 0`. If `hi` is a limiting kernel fork
of `f.hom` with leg `k.hom`, and `hr` a colimiting cokernel cofork of `f.adjoint` with
leg `k.adjoint`, then for `g : Z ⟶ X` with `wg : g ≫ f = 0`, every `m : Z ⟶ K`
satisfying `m ≫ k = g` equals `kernelLift k f w hi hr g wg`.
