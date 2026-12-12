/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEilenbergMoore

/-!
# Lifting the chosen augmentation section of the Eilenberg–Moore bar

The section of the forgotten augmentation is the unit on the algebra carrier.
This specific section lifts to the original degree-zero algebra precisely when
the algebra action is invertible. In that case the lift is the inverse of the
original degree-zero augmentation.
-/

public noncomputable section

open CategoryTheory Opposite

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C}

local notation "Δ₀" => op (SimplexCategory.mk 0)
local notation "degreeZero" A:arg => Functor.obj (Comma.left (emEvaluatedAugmented A)) Δ₀

/-- The degree-zero component of the original algebra-valued bar augmentation. -/
abbrev emAugmentationAtZero (A : T.Algebra) : degreeZero A ⟶ A :=
  (emEvaluatedAugmented A).hom.app Δ₀

private theorem forget_augmentationZero (A : T.Algebra) :
    T.forget.map (emAugmentationAtZero A) = A.a :=
  (SimplicialObject.Augmented.whiskeringObj_obj_hom_app_mk
    T.forget (emEvaluatedAugmented A) 0).symm.trans (emLiteralAugmented_hom_zero A)

private theorem action_unit_of_emExtra_lift (A : T.Algebra) (s : A ⟶ degreeZero A)
    (hs : T.forget.map s = (emExtra A).s') : A.a ≫ T.η.app A.A = 𝟙 _ := by
  have hf : s.f = T.η.app A.A := hs.trans (emExtra_s' A)
  have h := s.h
  change T.toFunctor.map s.f ≫ T.μ.app A.A = A.a ≫ s.f at h
  rw [hf] at h
  exact h.symm.trans (T.right_unit A.A)

/-- A lift of the chosen section is a two-sided inverse to the actual degree-zero
augmentation in the Eilenberg–Moore category. -/
theorem emExtra_lift_inverse (A : T.Algebra) (s : A ⟶ degreeZero A)
    (hs : T.forget.map s = (emExtra A).s') :
    s ≫ emAugmentationAtZero A = 𝟙 A ∧ emAugmentationAtZero A ≫ s = 𝟙 (degreeZero A) := by
  constructor <;> apply T.forget.map_injective
  · rw [T.forget.map_comp, T.forget.map_id, hs, emExtra_s', forget_augmentationZero]
    exact A.unit
  · rw [T.forget.map_comp, T.forget.map_id, hs, emExtra_s', forget_augmentationZero]
    exact action_unit_of_emExtra_lift A s hs

/-- The chosen carrier section of the actual augmented bar lifts uniquely to an algebra
morphism into its original degree-zero algebra if and only if the action is an isomorphism. -/
theorem emExtra_existsUnique_lift_iff_isIso (A : T.Algebra) :
    (∃! s : A ⟶ degreeZero A, T.forget.map s = (emExtra A).s') ↔ IsIso A.a := by
  constructor
  · rintro ⟨s, hs, _⟩
    exact ⟨⟨T.η.app A.A, action_unit_of_emExtra_lift A s hs, A.unit⟩⟩
  · intro ha
    let : IsIso A.a := ha
    let ε : degreeZero A ⟶ A := emAugmentationAtZero A
    have hε : T.forget.map ε = A.a := forget_augmentationZero A
    let : IsIso (T.forget.map ε) := hε.symm ▸ ha
    let : IsIso ε := isIso_of_reflects_iso ε T.forget
    have hη : T.forget.map (inv ε) = (emExtra A).s' := by
      have he : T.forget.map (inv ε) ≫ A.a = 𝟙 (T.forget.obj A) := by
        rw [← hε, ← T.forget.map_comp, IsIso.inv_hom_id, T.forget.map_id]
      have he' : T.forget.map (inv ε) = T.η.app A.A := (cancel_mono A.a).mp
        (he.trans A.unit.symm)
      exact he'.trans (emExtra_s' A).symm
    exact ⟨inv ε, hη, fun s hs ↦ T.forget.map_injective (hs.trans hη.symm)⟩

end CategoryTheory.Monad
