/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransTransportComponents

/-!
# Components of the exact whole whiskering identifications

The already constructed right and mixed whole whiskering Isos have
identity components after their proved endpoint transports. These
generic equations preserve all modification naturality and do not alter
the original pseudofunctor or strong-transformation definitions.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB uC vC wC uD vD wD

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]

/-- The whole repeated right-whiskering identification has its original identity forward
component. -/
theorem rightComposite_hom_app_heq {F G : A ⥤ᵖ B} (η : F ⟶ G)
    (L : B ⥤ᵖ C) (Q : C ⥤ᵖ D) (a : A) :
    HEq ((rightComposite η L Q).hom.as.app a) (𝟙 (Q.map (L.map (η.app a)))) := by
  have h := transportEqIso_inv_app_heq (comp_assoc F L Q) (comp_assoc G L Q)
    (pfWhiskerRight η (L.comp Q)) (pfWhiskerRight (pfWhiskerRight η L) Q)
    (pfWhiskerRight_comp_pf η).symm a
  exact h

/-- The complete inverse right identification retains that same identity component. -/
theorem rightComposite_inv_app_heq {F G : A ⥤ᵖ B} (η : F ⟶ G)
    (L : B ⥤ᵖ C) (Q : C ⥤ᵖ D) (a : A) :
    HEq ((rightComposite η L Q).inv.as.app a) (𝟙 (Q.map (L.map (η.app a)))) := by
  have h := transportEqIso_hom_app_heq (comp_assoc F L Q) (comp_assoc G L Q)
    (pfWhiskerRight η (L.comp Q)) (pfWhiskerRight (pfWhiskerRight η L) Q)
    (pfWhiskerRight_comp_pf η).symm a
  exact h

/-- The whole mixed whiskering identification has the exact original identity forward component. -/
theorem mixed_hom_app_heq {F G : B ⥤ᵖ C} (η : F ⟶ G)
    (K : A ⥤ᵖ B) (Q : C ⥤ᵖ D) (a : A) :
    HEq ((mixed η K Q).hom.as.app a) (𝟙 (Q.map (η.app (K.obj a)))) := by
  have h := transportEqIso_inv_app_heq (comp_assoc K F Q) (comp_assoc K G Q)
    (pfWhiskerLeft K (pfWhiskerRight η Q)) (pfWhiskerRight (pfWhiskerLeft K η) Q)
    (pfWhiskerRight_pfWhiskerLeft η).symm a
  exact h

/-- The entire inverse mixed identification retains the same original identity component. -/
theorem mixed_inv_app_heq {F G : B ⥤ᵖ C} (η : F ⟶ G)
    (K : A ⥤ᵖ B) (Q : C ⥤ᵖ D) (a : A) :
    HEq ((mixed η K Q).inv.as.app a) (𝟙 (Q.map (η.app (K.obj a)))) := by
  have h := transportEqIso_hom_app_heq (comp_assoc K F Q) (comp_assoc K G Q)
    (pfWhiskerLeft K (pfWhiskerRight η Q)) (pfWhiskerRight (pfWhiskerLeft K η) Q)
    (pfWhiskerRight_pfWhiskerLeft η).symm a
  exact h

end CategoryTheory.Pseudofunctor.StrongTrans
