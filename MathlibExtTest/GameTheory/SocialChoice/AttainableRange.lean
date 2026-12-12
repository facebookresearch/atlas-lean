/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.AttainableRange
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

namespace MathlibExtTest.GameTheory.SocialChoice.AttainableRange

open MathlibExt.GameTheory.SocialChoice.AttainableRange
open MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaiteWanted

-- Four names on every ballot, but only three selectable: take the single voter's favorite
-- among 0,1,2, not their overall favorite when that is 3.
private noncomputable def better (o : StrictTotalOrder (Fin 4)) (a b : Fin 4) : Fin 4 := by
  classical exact if o.lt a b then a else b
private noncomputable def restricted : SocialChoiceFunction (Fin 4) Unit := fun P =>
  better (P ()) (better (P ()) 0 1) 2
private abbrev Weak (o : StrictTotalOrder (Fin 4)) (a b : Fin 4) := a = b ∨ o.lt a b
private lemma pair_top (o : StrictTotalOrder (Fin 4)) (a b : Fin 4) :
    Weak o (better o a b) a ∧ Weak o (better o a b) b := by
  classical
  by_cases h : o.lt a b
  · simp [better, h, Weak]
  · rw [better, ite_eq_right h]; refine ⟨?_, .inl rfl⟩
    by_cases he : b = a
    · exact .inl he
    · exact .inr ((o.total he).resolve_right h)
private lemma chain {o : StrictTotalOrder (Fin 4)} {a b c : Fin 4}
    (h : Weak o a b) (g : Weak o b c) : Weak o a c := by
  rcases h with rfl | h; exact g
  rcases g with rfl | g; exact .inr h
  exact .inr (o.trans h g)
private lemma top (P : Profile (Fin 4) Unit) (a : Fin 4) (ha : a ≠ 3) :
    Weak (P ()) (restricted P) a := by
  have x := pair_top (P ()) 0 1
  have y := pair_top (P ()) (better (P ()) 0 1) 2
  fin_cases a
  · exact chain y.1 x.1
  · exact chain y.1 x.2
  · exact y.2
  · exact (ha rfl).elim
private lemma missing (P : Profile (Fin 4) Unit) : restricted P ≠ 3 := by
  classical unfold restricted better; split_ifs <;> decide
private def favor (a : Fin 4) : StrictTotalOrder (Fin 4) :=
  let e := Equiv.swap a 0
  ⟨fun x y => e x < e y, fun _ => lt_irrefl _, fun h g => h.trans g,
    fun ne => lt_or_gt_of_ne (e.injective.ne ne)⟩
private lemma attained (a : Fin 4) (h : a ≠ 3) : a ∈ Set.range restricted := by
  let P : Profile (Fin 4) Unit := fun _ => favor a
  refine ⟨P, ?_⟩; rcases top P a h with e | lt
  · exact e
  · change Equiv.swap a 0 (restricted P) < Equiv.swap a 0 a at lt
    simp at lt

example : IsStrategyProof restricted ∧ (∀ a, a ∈ Set.range restricted ↔ a ≠ 3) ∧
    ¬ IsDictatorial restricted := by
  have outside : (3 : Fin 4) ∉ Set.range restricted := fun ⟨P, h⟩ => missing P h
  let a : Set.range restricted := ⟨0, attained 0 (by decide)⟩
  let b : Set.range restricted := ⟨1, attained 1 (by decide)⟩
  let c : Set.range restricted := ⟨2, attained 2 (by decide)⟩
  have three : ∃ x y z : Set.range restricted, x ≠ y ∧ x ≠ z ∧ y ≠ z :=
    ⟨a, b, c, fun h => (by decide : (0 : Fin 4) ≠ 1) (congrArg Subtype.val h),
      fun h => (by decide : (0 : Fin 4) ≠ 2) (congrArg Subtype.val h),
      fun h => (by decide : (1 : Fin 4) ≠ 2) (congrArg Subtype.val h)⟩
  refine ⟨(strategyProof_iff_range restricted three).mpr ⟨(), ?_⟩,
    fun x => ⟨fun ⟨P, he⟩ => he ▸ missing P, attained x⟩, missing_not_global restricted outside⟩
  intro P x hx hne
  exact (top P x (fun eq => outside (eq ▸ hx))).resolve_left hne.symm

-- Check the binary example in the same strict-order interface, including the split ballot:
-- the designated alternative is not elected unless both voters rank it first.
example : ∃ F : SocialChoiceFunction Bool (Fin 2), IsOnto F ∧ IsStrategyProof F ∧
    (∀ P, (P 0).lt true false → (P 1).lt false true → F P = false) ∧ ¬ IsDictatorial F := by
  obtain ⟨F, win, onto, truth, nond⟩ := binary_sharp
  refine ⟨F, onto, truth, fun P _ h => Bool.eq_false_iff.mpr ?_, nond⟩
  intro eq; exact (P 1).irrefl _ ((P 1).trans h ((win P).mp eq 1))

end MathlibExtTest.GameTheory.SocialChoice.AttainableRange
