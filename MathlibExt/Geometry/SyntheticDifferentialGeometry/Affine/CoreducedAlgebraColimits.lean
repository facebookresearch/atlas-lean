/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ReductionPresheaf

import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# Coreduced affine representables of algebra colimits

A colimit of real algebras gives a limit of affine representables. If the representables
of the diagram algebras have invertible shape unit, so does the representable of the
colimit algebra. This is a limit comparison in presheaves, not a presheaf colimit.
At each stage the shaped cone evaluates the same limit of sets at the reduced test algebra.
-/

noncomputable section

open CategoryTheory Limits Opposite CommAlgCat

namespace SyntheticDifferentialGeometry.Affine

universe u v w

variable {J : Type u} [Category.{v} J] {F : J ⥤ CommAlgCat.{0} ℝ}

public section

/-- Taking opposites and applying the native universe-lifted Yoneda functor sends any
real algebra colimit cocone to a limit cone of affine representables. -/
def yonedaAlgebraCoconeIsLimit (C : Cocone F) (hC : IsColimit C) :
    IsLimit ((uliftYoneda.{w} (C := Locus)).mapCone C.op) :=
  isLimitOfPreserves uliftYoneda.{w} hC.op

end

private def shapedYonedaAlgebraCoconeIsLimit (C : Cocone F) (hC : IsColimit C) :
    IsLimit (infinitesimalShape.{w}.mapCone ((uliftYoneda.{w} (C := Locus)).mapCone C.op)) := by
  apply evaluationJointlyReflectsLimits
  intro U
  change IsLimit ((coyoneda.obj (locusReduction.op.obj U) ⋙ uliftFunctor.{w}).mapCone C.op)
  exact isLimitOfPreserves _ hC.op

public section

/-- For any actual colimit cocone of real algebras, invertibility of the shape unit on
every represented diagram algebra implies invertibility on its represented colimit.
The indexing category need not be nonempty or filtered. -/
theorem isIso_shapeUnit_yoneda_of_isColimit (C : Cocone F) (hC : IsColimit C)
    (h : ∀ j, IsIso (shapeUnit.app (uliftYoneda.{w}.obj (op (F.obj j))))) :
    IsIso (shapeUnit.app (uliftYoneda.{w}.obj (op C.pt))) := by
  let Y := uliftYoneda.{w} (C := Locus)
  let S := infinitesimalShape.{w}
  let P := Y.mapCone C.op
  let Q := S.mapCone P
  let i : F.op ⋙ Y ≅ (F.op ⋙ Y) ⋙ S := NatIso.ofComponents
    (fun j ↦ @asIso _ _ _ _ (shapeUnit.app (Y.obj (op (F.obj j.unop)))) (h j.unop))
    (fun f ↦ shapeUnit.naturality (Y.map (F.op.map f)))
  let m : (Cone.postcompose i.hom).obj P ⟶ Q :=
    { hom := shapeUnit.app P.pt
      w := fun j ↦ (shapeUnit.naturality (P.π.app j)).symm }
  have hP := yonedaAlgebraCoconeIsLimit.{_, _, w} C hC
  have hQ := shapedYonedaAlgebraCoconeIsLimit.{_, _, w} C hC
  have : IsIso m := ((IsLimit.postcomposeHomEquiv i P).symm hP).hom_isIso hQ m
  exact inferInstanceAs (IsIso ((Cone.forget ((F.op ⋙ Y) ⋙ S)).map m))

/-- Applying the shape unit to a colimit point and then taking the component at `j`
precomposes with the native algebra coprojection and postcomposes with the actual
nilradical quotient of the test algebra. -/
theorem shapeUnit_yoneda_coconeLeg_app (C : Cocone F) (T : CommAlgCat.{0} ℝ)
    (f : C.pt ⟶ T) (j : J) :
    ((infinitesimalShape.map (uliftYoneda.{w}.map (C.ι.app j).op)).app (op (op T))
      ((shapeUnit.app (uliftYoneda.{w}.obj (op C.pt))).app (op (op T))
        (ULift.up f.op))).down.unop = C.ι.app j ≫ f ≫ (reductionUnit ℝ).app T := rfl

/-- The reduced component maps of an actual colimit point satisfy the compatibility
of the original algebra diagram. -/
theorem shapeUnit_yoneda_coconeLeg_compatible (C : Cocone F) (T : CommAlgCat.{0} ℝ)
    (f : C.pt ⟶ T) {j k : J} (g : j ⟶ k) :
    F.map g ≫ ((infinitesimalShape.map (uliftYoneda.{w}.map (C.ι.app k).op)).app (op (op T))
      ((shapeUnit.app (uliftYoneda.{w}.obj (op C.pt))).app (op (op T))
        (ULift.up f.op))).down.unop =
      ((infinitesimalShape.map (uliftYoneda.{w}.map (C.ι.app j).op)).app (op (op T))
        ((shapeUnit.app (uliftYoneda.{w}.obj (op C.pt))).app (op (op T))
          (ULift.up f.op))).down.unop := by
  rw [shapeUnit_yoneda_coconeLeg_app, shapeUnit_yoneda_coconeLeg_app, ← Category.assoc,
    ← Category.assoc, C.w g, Category.assoc]

end

end SyntheticDifferentialGeometry.Affine
