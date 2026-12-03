/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Author: @toskua
/-
Adapted from `SyntheticGeometry/Topos/PresheafPower.lean` (Apache License 2.0):
the constant family is generalized to an arbitrary family of presheaves.
-/
module

public import Mathlib.CategoryTheory.Sites.IsSheafFor

/-!
# Pointwise products of presheaves

Descent for a presieve is preserved by an arbitrary pointwise product of type-valued
presheaves. The index and value universes are independent. Powers are the special case of a
constant family, including the empty power.
-/

@[expose] public section

namespace CategoryTheory.Presheaf

universe u v w wι

variable {C : Type u} [Category.{v} C] {ι : Type wι}

/-- The pointwise product of a family of type-valued presheaves. -/
def pi (P : ι → Cᵒᵖ ⥤ Type w) : Cᵒᵖ ⥤ Type (max w wι) where
  obj X := ∀ i, (P i).obj X
  map f := ↾fun s i ↦ (P i).map f (s i)
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

/-- Pointwise products glue whenever every factor glues for the presieve. -/
theorem pi_isSheafFor (P : ι → Cᵒᵖ ⥤ Type w) {X : C} (R : Presieve X)
    (hR : ∀ i, R.IsSheafFor (P i)) : R.IsSheafFor (pi P) := by
  intro x hx
  let xi (i : ι) : R.FamilyOfElements (P i) := fun _ f hf ↦ x f hf i
  have hxi (i : ι) : (xi i).Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
    exact congrFun (hx g₁ g₂ hf₁ hf₂ hcomm) i
  let ti (i : ι) := (hR i (xi i) (hxi i)).choose
  have hti (i : ι) : (xi i).IsAmalgamation (ti i) :=
    (hR i (xi i) (hxi i)).choose_spec.1
  refine ⟨ti, ?_, ?_⟩
  · intro Y f hf
    funext i
    exact hti i f hf
  · intro t' ht'
    funext i
    apply (hR i (xi i) (hxi i)).choose_spec.2
    intro Y f hf
    exact congrFun (ht' f hf) i

end CategoryTheory.Presheaf
