/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Preference.AlternativeBasedSearch
import Mathlib.Data.Fintype.EquivFin

/-!
# Tests for alternative-based search

Three choice processes on `Bool`. From a singleton menu, each chooses its alternative at every
time.
* `chooseAll` chooses the whole menu at every time. A constant utility with the menus as search
  sets represents it, so its two relations satisfy only weak cycles.
* `best` chooses `true` from the menu of both alternatives at every time. The utility that ranks
  `true` above `false`, with the menus as search sets, represents it. No alternative replaces
  another, so its two relations satisfy only weak cycles, and the theorem also gives a
  representation.
* `reversal` chooses `false`, then `true`, then `false` again from the menu of both alternatives.
  Each of `false` and `true` replaces the other, so the two relations do not satisfy only weak
  cycles, and `reversal` has no alternative-based search representation.
-/

namespace DomainsTest.Economics.Preference.AlternativeBasedSearch

open MathlibExt.Economics.Preference.AlternativeBasedSearch

-- The menu of both alternatives.
def both : {A : Set Bool // A.Nonempty} := ⟨Set.univ, Set.univ_nonempty⟩

-- Choose the whole menu at every time.
def chooseAll : ChoiceProcess Bool where
  choice A _ := A.1
  choice_subset _ _ := le_rfl
  choice_nonempty A _ := A.2

example : chooseAll.IsABSRepresentation (fun _ => 0) (fun A _ => A.1) :=
  ⟨fun A _ => ⟨le_rfl, A.2⟩, fun _ _ => le_rfl, fun A _ => by
    ext x
    simp [chooseAll]⟩

example : OnlyWeakCycles chooseAll.Replaces chooseAll.ChosenTogether :=
  (ChoiceProcess.exists_isABSRepresentation_iff_onlyWeakCycles chooseAll).1
    ⟨fun _ => 0, fun A _ => A.1, fun A _ => ⟨le_rfl, A.2⟩, fun _ _ => le_rfl, fun A _ => by
      ext x
      simp [chooseAll]⟩

open Classical in
-- Choose `true` from the menu of both alternatives, and the alternative of a singleton.
noncomputable def best : ChoiceProcess Bool where
  choice A _ := if A.1 = Set.univ then {true} else A.1
  choice_subset A _ := by
    split_ifs with h
    · exact h ▸ Set.subset_univ _
    · exact le_rfl
  choice_nonempty A _ := by
    split_ifs
    · exact Set.singleton_nonempty _
    · exact A.2

-- A nonempty menu of `Bool` other than the menu of both alternatives has one element.
private theorem eq_of_mem_of_ne_univ {A : Set Bool} (hA : A ≠ Set.univ) {x y : Bool}
    (hx : x ∈ A) (hy : y ∈ A) : x = y := by
  by_contra hxy
  refine hA (Set.eq_univ_of_forall fun z => ?_)
  cases x <;> cases y <;> cases z <;> simp_all

example : best.IsABSRepresentation (fun b => if b then 1 else 0) (fun A _ => A.1) := by
  classical
  refine ⟨fun A _ => ⟨le_rfl, A.2⟩, fun _ _ => le_rfl, fun A _ => ?_⟩
  ext x
  by_cases hA : A.1 = Set.univ
  · simp only [best, hA, ite_true, Set.mem_singleton_iff, Set.mem_univ, true_and,
      Set.mem_ofPred_eq]
    cases x <;> simp
  · simp only [best, hA, ite_false, Set.mem_ofPred_eq]
    exact ⟨fun hx => ⟨hx, fun y hy => (eq_of_mem_of_ne_univ hA hx hy) ▸ le_rfl⟩, fun h => h.1⟩

-- `best` chooses the same set from a menu at every time, so no alternative replaces another.
private theorem not_best_replaces (a b : Bool) : ¬ best.Replaces a b := by
  rintro ⟨A, s, t, hb, -, hnb⟩
  exact hnb hb

-- The relations of `best` satisfy only weak cycles, so the theorem gives a representation.
example : ∃ u S, best.IsABSRepresentation u S :=
  (ChoiceProcess.exists_isABSRepresentation_iff_onlyWeakCycles best).2
    fun _ _ _ hchain => hchain.imp fun a b _ => not_best_replaces a b

open Classical in
-- From the menu of both alternatives, choose `true` at time `2` and `false` at the other times;
-- choose the alternative of a singleton.
noncomputable def reversal : ChoiceProcess Bool where
  choice A t := if A.1 = Set.univ then (if t = 2 then {true} else {false}) else A.1
  choice_subset A t := by
    split_ifs with h
    · exact h ▸ Set.subset_univ _
    · exact h ▸ Set.subset_univ _
    · exact le_rfl
  choice_nonempty A t := by
    split_ifs
    · exact Set.singleton_nonempty _
    · exact Set.singleton_nonempty _
    · exact A.2

-- The times `1 + 1` and `2 + 1`.
private theorem one_add_one : (1 : ℕ+) + 1 = 2 := rfl

private theorem two_add_one_ne : (2 : ℕ+) + 1 ≠ 2 := by decide

-- `true` replaces `false`: it is chosen at time `2`, after `false` at time `1`.
private theorem reversal_replaces_true_false : reversal.Replaces true false :=
  ⟨both, 1, 1, by simp [reversal, both], by simp [reversal, both, one_add_one],
    by simp [reversal, both, one_add_one]⟩

-- `false` replaces `true`: it is chosen at time `3`, after `true` at time `2`.
private theorem reversal_replaces_false_true : reversal.Replaces false true :=
  ⟨both, 2, 1, by simp [reversal, both], by simp [reversal, both, two_add_one_ne],
    by simp [reversal, both, two_add_one_ne]⟩

theorem not_onlyWeakCycles_reversal :
    ¬ OnlyWeakCycles reversal.Replaces reversal.ChosenTogether := by
  intro h
  have hc := h false [true, false] rfl (by
    simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
    exact ⟨Or.inl reversal_replaces_false_true, Or.inl reversal_replaces_true_false⟩)
  simp only [List.isChain_cons_cons] at hc
  exact hc.1 reversal_replaces_false_true

example : ¬ ∃ u S, reversal.IsABSRepresentation u S := fun h =>
  not_onlyWeakCycles_reversal ((ChoiceProcess.exists_isABSRepresentation_iff_onlyWeakCycles _).1 h)

end DomainsTest.Economics.Preference.AlternativeBasedSearch
