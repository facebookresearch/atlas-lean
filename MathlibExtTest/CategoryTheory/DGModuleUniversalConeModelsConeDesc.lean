/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGModuleUniversalConeModelsConeDesc

/-! The cone descent restricts to `b` on the inclusion of `N`, and in each degree it is the
mapping-cone descent of the components of `h` and `b`. -/

namespace MathlibExtTest.CategoryTheory.DGModuleUniversalConeModelsConeDesc

open _root_.CategoryTheory
open CochainComplex CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels
open WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

universe u

variable (k : Type u) [Field k] (C : DGCat k) (M N V : RightModule k C) (f : M ⟶ N)
  (Q : ModuleConeModel f) (b : N ⟶ V) (h : DGHom k (-1) M V)
  (boundary : dgDifferential k (-1) h = moduleCycle (f ≫ b))

example (x : Cᵒᵖ) (r : ℤ) :
    (moduleComponent (dg_diagram_cone_desc k C M N V f Q b h boundary).map x).f r =
      (Q.valueIso x).hom.f r ≫
        (mappingCone.descCochain (moduleComponent f x)
          (DGFunctor.dgApp k (-1) x h : Cochain _ _ (-1))
          (Cochain.ofHom (moduleComponent b x)) (by omega)).v r r (by omega) :=
  (dg_diagram_cone_desc k C M N V f Q b h boundary).normalized x r

/-- On the inclusion of `N`, the descent is `b`. -/
example (x : Cᵒᵖ) (r : ℤ) :
    (moduleComponent Q.inclusion x).f r ≫
        (moduleComponent (dg_diagram_cone_desc k C M N V f Q b h boundary).map x).f r =
      (moduleComponent b x).f r := by
  rw [(dg_diagram_cone_desc k C M N V f Q b h boundary).normalized x r, ← Category.assoc,
    Q.inclusion_eq x r, mappingCone.inr_f_descCochain_v, Cochain.ofHom_v]

end MathlibExtTest.CategoryTheory.DGModuleUniversalConeModelsConeDesc
