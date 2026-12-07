/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Interchange

/-!
# A whole source modification carries the original interchanger square

The actual full source Iso is followed by both original projection
pseudofunctors. Complete interchanger naturality proves the conjugated
square at the new source transformation, without changing the fixed
endpoint transformation or any source one-cell naturality.
-/
@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB uC vC wC

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.InterchangerSourceComparison

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {F G : A ⥤ᵖ B} {R S : B ⥤ᵖ C}
  {η η' : F ⟶ G} (ν : η ≅ η') (θ : R ⟶ S)

/-- The whole first horizontal order follows the same complete source comparison. -/
def source := whiskerRightIso ((pfWhiskerRightFunctor (F) (G) (R)).mapIso ν) (pfWhiskerLeft G θ)

/-- Its entire opposite order follows the same source comparison under the other projection. -/
def target := whiskerLeftIso (pfWhiskerLeft F θ) ((pfWhiskerRightFunctor (F) (G) (S)).mapIso ν)

/-- Conjugate the actual interchanger by both whole source-image modifications. -/
def square := (source ν θ).symm ≪≫ interchanger η θ ≪≫ target ν θ

/-- The same complete interchanger is natural under the actual source modification. -/
theorem whole : square ν θ = interchanger η' θ := by
  apply Iso.ext
  apply (cancel_epi (source ν θ).hom).mp
  simp only [square, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  simpa only [Iso.trans_hom, source, target, whiskerLeftIso_hom,
    whiskerRightIso_hom, Functor.mapIso_hom, pfWhiskerRightFunctor]
    using (interchanger_nat_left ν.hom θ).symm

/-- The exact middle-image readback of the already constructed whole source-comparison square. -/
def ImageReadback (e : hcomp η θ ≅ hcomp' η θ) : Prop :=
  square ν θ = (source ν θ).symm ≪≫ e ≪≫ target ν θ

/-- An actual proved middle-image equality supplies that complete readback. -/
theorem imageReadback (e : hcomp η θ ≅ hcomp' η θ) (he : e = interchanger η θ) :
    ImageReadback ν θ e := by
  rw [he]
  rfl

/-- The exact whole source-comparison equation at its common original carriers. -/
def Statement : Prop := square ν θ = interchanger η' θ

/-- This named common-carrier statement is precisely the full modification equality. -/
theorem statement_iff : Statement ν θ ↔ square ν θ = interchanger η' θ := Iff.rfl

/-- The existing complete source comparison proves that exact whole equality. -/
theorem statement_proof : Statement ν θ := whole ν θ

end CategoryTheory.Pseudofunctor.InterchangerSourceComparison
