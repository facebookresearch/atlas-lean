/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.WhiskeringTransportComponents
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.IdentityComponentModification

/-!
# Equality characteristics of the original whole whiskering identifications

The actual repeated and mixed whiskering values differ only by the
proved whole endpoint types. Their existing complete comparison Isos
are equality Isos after that endpoint transport. Every component and
full naturality remains the same original data.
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

/-- The original repeated right-whiskering value is the whole direct value after its proved
endpoint transport. -/
theorem rightComposite_eq {F G : A ⥤ᵖ B} (η : F ⟶ G) (L : B ⥤ᵖ C) (Q : C ⥤ᵖ D) :
    pfWhiskerRight (pfWhiskerRight η L) Q =
      transportEndpoints (comp_assoc F L Q) (comp_assoc G L Q) (pfWhiskerRight η (L.comp Q)) :=
  eq_of_heq ((pfWhiskerRight_comp_pf η).trans
    ((transportEndpoints_heq ((comp_assoc F L Q)) ((comp_assoc G L Q))
      ((pfWhiskerRight η (L.comp Q)))).symm).symm)

/-- The whole original right-identification Iso is the equality Iso for that actual whole
transformation equality. -/
theorem rightComposite_eqToIso {F G : A ⥤ᵖ B} (η : F ⟶ G) (L : B ⥤ᵖ C) (Q : C ⥤ᵖ D) :
    rightComposite η L Q = eqToIso (rightComposite_eq η L Q) := by
  apply iso_eq_eqToIso (rightComposite_eq η L Q)
  intro a
  exact rightComposite_hom_app_heq η L Q a

/-- The original mixed value is literally the opposite whole mixed value after endpoint retyping. -/
theorem mixed_eq {F G : B ⥤ᵖ C} (η : F ⟶ G) (K : A ⥤ᵖ B) (Q : C ⥤ᵖ D) :
    pfWhiskerRight (pfWhiskerLeft K η) Q =
      transportEndpoints (comp_assoc K F Q) (comp_assoc K G Q)
        (pfWhiskerLeft K (pfWhiskerRight η Q)) :=
  eq_of_heq ((pfWhiskerRight_pfWhiskerLeft η).trans
    ((transportEndpoints_heq ((comp_assoc K F Q)) ((comp_assoc K G Q))
      ((pfWhiskerLeft K (pfWhiskerRight η Q)))).symm).symm)

/-- The complete original mixed-identification Iso is that same proved whole equality Iso. -/
theorem mixed_eqToIso {F G : B ⥤ᵖ C} (η : F ⟶ G) (K : A ⥤ᵖ B) (Q : C ⥤ᵖ D) :
    mixed η K Q = eqToIso (mixed_eq η K Q) := by
  apply iso_eq_eqToIso (mixed_eq η K Q)
  intro a
  exact mixed_hom_app_heq η K Q a

end CategoryTheory.Pseudofunctor.StrongTrans
