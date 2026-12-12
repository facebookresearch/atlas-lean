/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGModuleUniversalConeModelsConeMap

/-! The cone map restricts to `b` followed by the inclusion of `N'` on the inclusion of `N`, and
its components have the three prescribed blocks. -/

namespace MathlibExtTest.CategoryTheory.DGModuleUniversalConeModelsConeMap

open _root_.CategoryTheory
open CochainComplex CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels
open WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

universe u

variable (k : Type u) [Field k] (C : DGCat k) (M N M' N' : RightModule k C) (f : M ⟶ N)
  (g : M' ⟶ N') (Q : ModuleConeModel f) (Q' : ModuleConeModel g) (a : M ⟶ M') (b : N ⟶ N')
  (h : DGHom k (-1) M N')
  (boundary : dgDifferential k (-1) h = moduleCycle (f ≫ b) - moduleCycle (a ≫ g))

example (x : Cᵒᵖ) (r : ℤ) :
    (moduleComponent (dg_diagram_cone_map k C M N M' N' f g Q Q' a b h boundary).map x).f r ≫
        (Q'.valueIso x).hom.f r =
      (Q.valueIso x).hom.f r ≫
        ((mappingCone.fst (moduleComponent f x)).val.v r (r + 1) rfl ≫
          ((moduleComponent a x).f (r + 1) ≫
            (mappingCone.inl (moduleComponent g x)).v (r + 1) r (by omega) +
            (DGFunctor.dgApp k (-1) x h : Cochain _ _ (-1)).v (r + 1) r (by omega) ≫
              (mappingCone.inr (moduleComponent g x)).f r) +
          (mappingCone.snd (moduleComponent f x)).v r r (by omega) ≫
            (moduleComponent b x).f r ≫ (mappingCone.inr (moduleComponent g x)).f r) :=
  (dg_diagram_cone_map k C M N M' N' f g Q Q' a b h boundary).normalized x r

/-- On the inclusion of `N`, the cone map is `b` followed by the inclusion of `N'`. -/
example (x : Cᵒᵖ) (r : ℤ) :
    (moduleComponent Q.inclusion x).f r ≫
        (moduleComponent (dg_diagram_cone_map k C M N M' N' f g Q Q' a b h boundary).map x).f r ≫
          (Q'.valueIso x).hom.f r =
      (moduleComponent b x).f r ≫ (mappingCone.inr (moduleComponent g x)).f r := by
  rw [(dg_diagram_cone_map k C M N M' N' f g Q Q' a b h boundary).normalized x r,
    ← Category.assoc, Q.inclusion_eq x r, Preadditive.comp_add, ← Category.assoc,
    mappingCone.inr_f_fst_v, Limits.zero_comp, zero_add, ← Category.assoc,
    mappingCone.inr_f_snd_v, Category.id_comp]

end MathlibExtTest.CategoryTheory.DGModuleUniversalConeModelsConeMap
