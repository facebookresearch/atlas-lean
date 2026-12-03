/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.MonoidWordPushoutUniversalProperty

/-!
# Reflexive monoid colimits from the original word-source producer

The certified source `MonSiftedColimit` already constructs the complete
monoid colimit on the original carrier. The walking reflexive pair is sifted;
closed braided tensor preserves its colimits. Specialization therefore
produces the actual reflexive coequalizers required by adjoint lifting.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
universe u v

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Mon.ReflexiveFromWord

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalClosed C] [HasCoequalizers C]

local instance underlyingReflexiveColimits : HasColimitsOfShape WalkingReflexivePair C :=
  hasReflexiveCoequalizers_iff.mpr inferInstance

local instance tensorLeftReflexive : ∀ X : C,
    PreservesColimitsOfShape WalkingReflexivePair (tensorLeft X) := fun _ => inferInstance

local instance tensorRightReflexive : ∀ X : C,
    PreservesColimitsOfShape WalkingReflexivePair (tensorRight X) :=
  fun X => preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

/-- The actual monoid point is the original complete word-source colimit. -/
def monoid (F : WalkingReflexivePair ⥤ Mon C) : Mon C :=
  MonoidWordPushout.MonSiftedColimit.monoid F

/-- Every original monoid-diagram map and its original underlying leg
belong to the actual word-source monoid colimit cocone. -/
def cocone (F : WalkingReflexivePair ⥤ Mon C) : Cocone F :=
  MonoidWordPushout.MonSiftedColimit.cocone F

/-- The entire actual word-source monoid-colimit universal property. -/
def isColimit (F : WalkingReflexivePair ⥤ Mon C) : IsColimit (cocone F) :=
  MonoidWordPushout.MonSiftedColimit.isColimit F

/-- The carrier is the original underlying colimit, with its original
chosen colimit cocone and no replacement carrier. -/
theorem monoid_carrier (F : WalkingReflexivePair ⥤ Mon C) :
    (monoid F).X = colimit (F ⋙ Mon.forget C) := rfl

/-- Closed braided bases supply reflexive coequalizers on the existing
monoid category using the original complete word-source construction. -/
theorem hasReflexiveCoequalizers : HasReflexiveCoequalizers (Mon C) := by
  let : HasColimitsOfShape WalkingReflexivePair (Mon C) :=
    { has_colimit := fun F => ⟨⟨{ cocone := cocone F, isColimit := isColimit F }⟩⟩ }
  exact hasReflexiveCoequalizers_iff.mp inferInstance

end CategoryTheory.Mon.ReflexiveFromWord

end
