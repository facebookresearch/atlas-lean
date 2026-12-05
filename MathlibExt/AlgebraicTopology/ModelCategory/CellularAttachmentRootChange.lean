/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.FixedLabelAttachments

/-! Actual cobase change of a fixed-label attachment, preserving both original cofans and labels. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
universe wK wL u v

open CategoryTheory Limits

namespace HomotopicalAlgebra.FixedLabelAttachments.Attachment

variable {C : Type u} [Category.{v} C] [HasPushouts C]
  {K : Type wK} {A B : K → C} {f : ∀ k, A k ⟶ B k}
  {L : K → Type wL} {X Y : C} (T : FixedLabelAttachments.Attachment f L X) (g : X ⟶ Y)

/-- The actual original root pushout retains every original occurrence and generating arrow. -/
def cobaseChange : FixedLabelAttachments.Attachment f L Y where
  point := pushout T.root g
  sourceCofan := T.sourceCofan
  targetCofan := T.targetCofan
  sourceIsColimit := T.sourceIsColimit
  targetIsColimit := T.targetIsColimit
  boundary := T.boundary ≫ g
  left := T.left
  left_inj := T.left_inj
  root := pushout.inr T.root g
  target := T.target ≫ pushout.inl T.root g
  isPushout := (T.isPushout.flip.paste_vert (IsPushout.of_hasPushout T.root g)).flip

/-- Every original boundary map is changed by the same supplied root map. -/
@[reassoc]
theorem cobaseChange_boundaryAt (k : K) (a : L k) :
    (T.cobaseChange g).boundaryAt k a = T.boundaryAt k a ≫ g := by
  exact (Category.assoc _ _ _).symm

/-- Every original cell map uses the same actual pushout leg and original occurrence. -/
@[reassoc]
theorem cobaseChange_cellAt (k : K) (a : L k) :
    (T.cobaseChange g).cellAt k a = T.cellAt k a ≫ pushout.inl T.root g := by
  exact (Category.assoc _ _ _).symm

end HomotopicalAlgebra.FixedLabelAttachments.Attachment
