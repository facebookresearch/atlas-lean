/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Actual strong comparison from equality of whole native pseudofunctors

Equality of complete original pseudofunctor records transports only
the genuine identity transformation and pointwise identity equivalences.
All object, one-cell, two-cell and constraint maps remain the same data.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B] {F G : A ⥤ᵖ B}

/-- The complete record equality transports the actual identity strong transformation. -/
def equalityStrong (h : F = G) : F ⟶ G := by
  cases h
  exact StrongTrans.id F

/-- Equal endpoint records retain the complete equality transformation. -/
theorem equalityStrong_heq {F₀ F₁ G₀ G₁ : A ⥤ᵖ B}
    (hF : F₀ = F₁) (hG : G₀ = G₁) (h₀ : F₀ = G₀) (h₁ : F₁ = G₁) :
    HEq (equalityStrong h₀) (equalityStrong h₁) := by
  cases hF
  cases hG
  rfl

/-- Each component is the identity equivalence transported by that SAME whole record equality. -/
def equalityStrongPoint (h : F = G) (a : A) : Bicategory.Equivalence (F.obj a) (G.obj a) := by
  cases h
  exact Bicategory.Equivalence.id (F.obj a)

/-- The pointwise equivalence retains precisely the component of the SAME equality strong transformation. -/
theorem equalityStrongPoint_hom (h : F = G) (a : A) :
    (equalityStrongPoint h a).hom = (equalityStrong h).app a := by
  cases h
  rfl

end CategoryTheory.Pseudofunctor
