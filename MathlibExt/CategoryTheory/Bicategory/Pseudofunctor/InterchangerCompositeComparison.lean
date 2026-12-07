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
# Whole two-stage interchanger comparison at explicit Hom carriers

The two given transformations, direct value, endpoint and genuine
comparison are retained as typed whole terms. The complete seven-factor
interchanger paste is proved from the actual modification naturality and
the original composition law; no pasting equation is supplied as input.
-/
@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB uC vC wC

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.InterchangerCompositeComparison

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]

/-- The same full transformations and actual comparison, at explicit native Hom-category objects. -/
structure Data (F₀ F₁ F₂ : A ⥤ᵖ B) (R S : B ⥤ᵖ C) where
  /-- The entire originally given first transformation. -/
  first : F₀ ⟶ F₁
  /-- The complete original second transformation. -/
  second : F₁ ⟶ F₂
  /-- The original direct transformation at the same endpoints. -/
  direct : F₀ ⟶ F₂
  /-- The fixed whole endpoint transformation. -/
  endpoint : R ⟶ S
  /-- The genuine supplied native composite-to-direct modification. -/
  comparison : first ≫ second ≅ direct

/-- Retain every original term and its actual composition comparison. -/
def ofIso {F₀ F₁ F₂ : A ⥤ᵖ B} {R S : B ⥤ᵖ C}
    (η₀₁ : F₀ ⟶ F₁) (η₁₂ : F₁ ⟶ F₂) (η₀₂ : F₀ ⟶ F₂)
    (α : R ⟶ S) (μ : η₀₁ ≫ η₁₂ ≅ η₀₂) : Data F₀ F₁ F₂ R S :=
  ⟨η₀₁, η₁₂, η₀₂, α, μ⟩

variable {F₀ F₁ F₂ : A ⥤ᵖ B} {R S : B ⥤ᵖ C} (d : Data F₀ F₁ F₂ R S)

/-- The whole comparison under the first original projection. -/
def firstImage := (pfWhiskerRightFunctor (F₀) (F₂) (R)).mapIso d.comparison
/-- Its complete opposite image under the same original projection functor. -/
def secondImage := (pfWhiskerRightFunctor (F₀) (F₂) (S)).mapIso d.comparison

/-- The original seven-factor paste retains both first-stage interchangers and their literal compositors. -/
def paste := interchangerCompositePaste d.first d.second d.endpoint

/-- The complete two-stage interchanger equation, before any native component extraction. -/
def Statement : Prop :=
  whiskerRightIso (firstImage d) (pfWhiskerLeft F₂ d.endpoint) ≪≫
      interchanger d.direct d.endpoint =
    paste d ≪≫ whiskerLeftIso (pfWhiskerLeft F₀ d.endpoint) (secondImage d)

/-- The proved whole equation at the same typed original boundary. -/
structure Realization where
  /-- The full composition pasting, derived from actual naturality. -/
  pasting : Statement d

/-- Derive the whole equation from the original comparison and two-stage composition law. -/
theorem realize : Realization d :=
  ⟨interchanger_triangle d.first d.second d.direct d.endpoint d.comparison⟩

end CategoryTheory.Pseudofunctor.InterchangerCompositeComparison
