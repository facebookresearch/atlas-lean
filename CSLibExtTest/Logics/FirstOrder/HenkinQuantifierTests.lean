/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.FirstOrder.HenkinQuantifiers

/-! # Henkin quantifier regression tests -/

set_option autoImplicit false

namespace Cslib.Logic.Henkin

open FirstOrder

private def copies (xs ys : Fin 1 → Bool) : Prop := ys 0 = xs 0

-- An allowed dependency permits copying the input.
example : (Prefix.H 1).Realize copies := by
  refine ⟨fun j xs ↦ xs ⟨j, rfl⟩, ?_⟩
  intro xs
  rfl

-- Neither constant witness works when that dependency is removed.
example : ¬ (Prefix.independent 1 1).Realize copies := by
  rw [Prefix.realize_independent_iff]
  rintro ⟨ys, h⟩
  have hfalse := h (fun _ ↦ false)
  have htrue := h (fun _ ↦ true)
  change ys 0 = false at hfalse
  change ys 0 = true at htrue
  simp only [hfalse, Bool.false_eq_true] at htrue

example : (Prefix.E 2).dependsOn (0 : Fin 2) (1 : Fin 4) := by
  change (0 : ℕ) = 0
  rfl

example : ¬ (Prefix.E 2).dependsOn (1 : Fin 2) (1 : Fin 4) := by
  change (1 : ℕ) ≠ 0
  decide

example : (Prefix.E 2).dependsOn (1 : Fin 2) (2 : Fin 4) := by
  change (1 : ℕ) = 1
  rfl

example : ¬ (Prefix.E 2).dependsOn (0 : Fin 2) (2 : Fin 4) := by
  change (0 : ℕ) ≠ 1
  decide

example : (⟨2, 2, Prefix.H 2⟩ : Quantifier) ∈ Hω := ⟨2, le_rfl, rfl⟩
example : (⟨2, 4, Prefix.E 2⟩ : Quantifier) ∈ Eω := ⟨2, le_rfl, rfl⟩

-- The quantifier also realizes an ordinary equality matrix in a first-order structure.
private def copyingSentence (L : Language) : Sentence L Set.univ :=
  .branch (Prefix.H 1) (Set.mem_univ _) <|
    .ordinary (.equal (.var (Sum.inr 0)) (.var (Sum.inr 1)))

example (L : Language) [L.Structure Bool] :
    (copyingSentence L).Realize (Empty.elim : Empty → Bool) Fin.elim0 := by
  change (Prefix.H 1).Realize _
  refine ⟨fun j xs ↦ xs ⟨j, rfl⟩, ?_⟩
  intro xs
  rfl

-- A witness may use an outer assignment even if its own prefix has no universal variables.
private def outerCopyingSentence (L : Language) : Sentence L Set.univ :=
  .all <| .branch (Prefix.independent 0 1) (Set.mem_univ _) <|
    .ordinary (.equal (.var (Sum.inr 0)) (.var (Sum.inr 1)))

example (L : Language) [L.Structure Bool] :
    (outerCopyingSentence L).Realize (Empty.elim : Empty → Bool) Fin.elim0 := by
  intro outer
  exact ⟨fun _ _ ↦ outer, fun _ ↦ rfl⟩

end Cslib.Logic.Henkin
