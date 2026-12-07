/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.InterchangerTriangle

/-!
# Realize a whole interchanger comparison from the same given modification

The source, target, endpoint and given comparison are stored as actual
Hom-category objects. Their whole interchanger equation is constructed
from the modification's original naturality. No pasting equation is an
input field.
-/
@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB uC vC wC

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.InterchangerComparison

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]

/-- The same entire Hom-category objects and supplied genuine modification. -/
structure Data (F G : A ⥤ᵖ B) (R S : B ⥤ᵖ C) where
  /-- The original complete source transformation. -/
  source : F ⟶ G
  /-- The unchanged original direct transformation. -/
  target : F ⟶ G
  /-- The fixed original endpoint transformation. -/
  endpoint : R ⟶ S
  /-- The actual whole given comparison. -/
  comparison : source ≅ target

/-- Record the given whole terms without reconstructing any native constructor. -/
def ofIso {F G : A ⥤ᵖ B} {R S : B ⥤ᵖ C} {η ξ : F ⟶ G}
    (θ : R ⟶ S) (μ : η ≅ ξ) : Data F G R S :=
  ⟨η, ξ, θ, μ⟩

variable {F G : A ⥤ᵖ B} {R S : B ⥤ᵖ C} (d : Data F G R S)

/-- The exact whole first image of the originally supplied modification. -/
def firstImage := (pfWhiskerRightFunctor (F) (G) (R)).mapIso d.comparison
/-- The entire opposite image uses the same original modification. -/
def secondImage := (pfWhiskerRightFunctor (F) (G) (S)).mapIso d.comparison

/-- The full original interchanger equation at the stored Hom-category boundary. -/
def Statement : Prop :=
  whiskerRightIso (firstImage d) (pfWhiskerLeft G d.endpoint) ≪≫
      interchanger d.target d.endpoint =
    interchanger d.source d.endpoint ≪≫
      whiskerLeftIso (pfWhiskerLeft F d.endpoint) (secondImage d)

/-- The whole equation is proved from the supplied modification's actual naturality. -/
structure Realization where
  /-- The complete interchanger pasting equation, constructed rather than assumed. -/
  pasting : Statement d

/-- Construct the whole comparison from the same given source, target and modification. -/
theorem realize : Realization d := by
  refine ⟨?_⟩
  apply Iso.ext
  change (pfWhiskerRightMod R d.comparison.hom ▷ pfWhiskerLeft G d.endpoint) ≫
      (interchanger d.target d.endpoint).hom =
    (interchanger d.source d.endpoint).hom ≫
      (pfWhiskerLeft F d.endpoint ◁ pfWhiskerRightMod S d.comparison.hom)
  exact interchanger_nat_left d.comparison.hom d.endpoint

end CategoryTheory.Pseudofunctor.InterchangerComparison
