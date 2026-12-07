/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Interchange
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransEndpointTransport

/-!
# Whole endpoint comparisons commute with the original interchanger

The original transformation and the genuine endpoint comparison are
recorded at explicit Hom-category carriers. Their full square is derived
from actual modification naturality; no image or pasting equation is an
input field.
-/
@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB uC vC wC

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.InterchangerEndpointComparison

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]

/-- The entire original terms and an actual whole endpoint comparison. -/
structure Data (F G : A ⥤ᵖ B) (R S : B ⥤ᵖ C) where
  /-- The unchanged original source transformation. -/
  source : F ⟶ G
  /-- The complete original endpoint transformation. -/
  first : R ⟶ S
  /-- The full compared endpoint at the same original carriers. -/
  second : R ⟶ S
  /-- The actual whole endpoint modification. -/
  comparison : first ≅ second

/-- Store the unchanged given whole terms without reconstructing native carrier records. -/
def ofIso {F G : A ⥤ᵖ B} {R S : B ⥤ᵖ C}
    (η : F ⟶ G) {α β : R ⟶ S} (μ : α ≅ β) : Data F G R S :=
  ⟨η, α, β, μ⟩

variable {F G : A ⥤ᵖ B} {R S : B ⥤ᵖ C} (d : Data F G R S)

/-- The whole endpoint modification at the entire first original source functor. -/
def firstImage := (StrongTrans.leftWhiskeringFunctor F R S).mapIso d.comparison
/-- Its unchanged full second restriction. -/
def secondImage := (StrongTrans.leftWhiskeringFunctor G R S).mapIso d.comparison

/-- The whole interchanger square with both complete endpoint restrictions. -/
def Statement : Prop :=
  whiskerLeftIso (pfWhiskerRight d.source R) (secondImage d) ≪≫
      interchanger d.source d.second =
    interchanger d.source d.first ≪≫
      whiskerRightIso (firstImage d) (pfWhiskerRight d.source S)

/-- The full proved square at the original typed Hom boundary. -/
structure Realization where
  /-- The actual whole naturality square, constructed rather than assumed. -/
  square : Statement d

/-- Derive the complete square from the supplied actual modification's original naturality. -/
theorem realize : Realization d := by
  refine ⟨?_⟩
  apply Iso.ext
  change (pfWhiskerRight d.source R ◁ pfWhiskerLeftMod G d.comparison.hom) ≫
      (interchanger d.source d.second).hom =
    (interchanger d.source d.first).hom ≫
      (pfWhiskerLeftMod F d.comparison.hom ▷ pfWhiskerRight d.source S)
  exact interchanger_nat_right d.source d.comparison.hom

end CategoryTheory.Pseudofunctor.InterchangerEndpointComparison
