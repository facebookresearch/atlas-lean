/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.GlueData
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import MathlibExt.CategoryTheory.GlueData.Types

/-!
# Effective gluing of ordinary monic presheaf gluing data

For `C : Type u` with `[Category.{v} C]`, ordinary gluing data valued in
`Cᵒᵖ ⥤ Type (max u w)` have monic chart maps and overlap pullback squares for any
selected gluing multicoequalizer. The object, arrow and extra value universes are independent.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.GlueData

open Limits

universe w v u

variable {C : Type u} [Category.{v} C]
variable (D : GlueData (Cᵒᵖ ⥤ Type (max u w)))
variable [HasMulticoequalizer D.diagram]

/-- For `C : Type u` with `[Category.{v} C]`,
`D : GlueData (Cᵒᵖ ⥤ Type (max u w))` and the selected
`[HasMulticoequalizer D.diagram]`, every chart map `D.ι i : D.U i ⟶ D.glued`
is monic. The site-object, site-arrow and extra value universes are independent. -/
instance presheaf_ι_mono (i : D.J) : Mono (D.ι i) := by
  let : ∀ X, Mono ((D.ι i).app X) := fun X ↦ by
    let F := (evaluation Cᵒᵖ (Type (max u w))).obj X
    let e := D.gluedIso F
    have h : (D.ι i).app X ≫ e.hom = (D.mapGlueData F).ι i :=
      D.ι_gluedIso_hom F i
    have : Mono ((D.ι i).app X ≫ e.hom) := by
      rw [h]
      exact types_ι_mono (D.mapGlueData F) i
    exact mono_of_mono ((D.ι i).app X) e.hom
  exact NatTrans.mono_of_mono_app (D.ι i)

private theorem presheaf_overlap_isPullback_app (X : Cᵒᵖ) (i j : D.J) :
    IsPullback ((D.f i j).app X) ((D.t i j ≫ D.f j i).app X)
      ((D.ι i).app X) ((D.ι j).app X) := by
  let F := (evaluation Cᵒᵖ (Type (max u w))).obj X
  let e := D.gluedIso F
  refine ((D.mapGlueData F).types_overlap_isPullback i j).of_iso'
    (Iso.refl _) (Iso.refl _) (Iso.refl _) e ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · exact (D.ι_gluedIso_hom F i).symm
  · exact (D.ι_gluedIso_hom F j).symm

/-- For `C : Type u` with `[Category.{v} C]`,
`D : GlueData (Cᵒᵖ ⥤ Type (max u w))` and the selected
`[HasMulticoequalizer D.diagram]`, the square with vertex `D.V (i, j)` and legs
`D.f i j`, `D.t i j ≫ D.f j i`, `D.ι i` and `D.ι j` is a pullback. -/
theorem presheaf_overlap_isPullback (i j : D.J) :
    IsPullback (D.f i j) (D.t i j ≫ D.f j i) (D.ι i) (D.ι j) := by
  have h : IsLimit (D.vPullbackCone i j) := evaluationJointlyReflectsLimits _ (fun X ↦
    ((D.vPullbackCone i j).isLimitMapConeEquiv
      ((evaluation Cᵒᵖ (Type (max u w))).obj X)).symm
        (presheaf_overlap_isPullback_app D X i j).isLimit)
  exact IsPullback.of_isLimit h

end CategoryTheory.GlueData
