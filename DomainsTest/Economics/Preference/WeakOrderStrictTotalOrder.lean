/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Preference.WeakOrderStrictTotalOrder

open MathlibExt.Economics
open MathlibExt.Order (StrictTotalOrder)

-- Scores 0, 1, 2, 2, …: there is a strict chain 3 ≻ 1 ≻ 0 but 2 and 3 tie.
private def cappedPreference : Preference ℕ where
  R a b := min b 2 ≤ min a 2
  complete _ _ := le_total _ _
  trans hab hbc := le_trans hbc hab

private theorem capped_strict_iff (a b : ℕ) :
    cappedPreference.StrictPref a b ↔ min b 2 < min a 2 :=
  (cappedPreference.strictPref_iff_not_reverse a b).trans Nat.not_le

example : IsStrictOrder ℕ cappedPreference.StrictPref where
  irrefl a ha := (Nat.lt_irrefl _) ((capped_strict_iff a a).mp ha)
  trans a b c hab hbc := (capped_strict_iff a c).mpr
    (Nat.lt_trans ((capped_strict_iff b c).mp hbc) ((capped_strict_iff a b).mp hab))

example : cappedPreference.StrictPref 3 1 ∧ cappedPreference.StrictPref 1 0 ∧
    cappedPreference.StrictPref 3 0 ∧ ¬ cappedPreference.StrictPref 0 3 := by
  simp only [capped_strict_iff]
  decide

example : ¬ cappedPreference.StrictPref 2 3 ∧ ¬ cappedPreference.StrictPref 3 2 := by
  simp only [capped_strict_iff]
  decide

private def natPreference : Preference ℕ where
  R a b := b ≤ a
  complete _ _ := le_total _ _
  trans hab hbc := le_trans hbc hab

private def descending : StrictTotalOrder ℕ where
  lt a b := b < a
  irrefl := Nat.lt_irrefl
  trans hab hbc := Nat.lt_trans hbc hab
  total hne := (lt_or_gt_of_ne hne).symm

private theorem natPreference_antisymm : Std.Antisymm natPreference.R :=
  ⟨fun _ _ hab hba => Nat.le_antisymm hba hab⟩

-- Independent witness for both directions, with the larger number preferred.
example : Std.Antisymm natPreference.R ∧ descending.lt = natPreference.StrictPref ∧
    ∀ a b, natPreference.R a b ↔ a = b ∨ descending.lt a b := by
  refine ⟨natPreference_antisymm, ?_, ?_⟩
  · funext a b
    exact propext ((natPreference.strictPref_iff_not_reverse a b).trans Nat.not_le).symm
  · intro a b
    change b ≤ a ↔ a = b ∨ b < a
    exact le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl)

-- Equality belongs to the weak relation only; reversing the strict comparison changes its truth.
example : natPreference.R 2 2 ∧ ¬ descending.lt 2 2 ∧ descending.lt 2 0 ∧
    ¬ natPreference.R 0 2 := by
  change 2 ≤ (2 : ℕ) ∧ ¬ 2 < (2 : ℕ) ∧ 0 < (2 : ℕ) ∧ ¬ 2 ≤ (0 : ℕ)
  decide

-- Public API clients: recover the expected direction, then construct the weak relation back.
example : ∃ S : StrictTotalOrder ℕ, S.lt 2 0 ∧ ¬ S.lt 0 2 := by
  obtain ⟨S, hs, _⟩ := (Preference.weak_order_strict_total_order.1 natPreference).2
    natPreference_antisymm
  refine ⟨S, ?_⟩
  simp only [hs, natPreference.strictPref_iff_not_reverse]
  change ¬ 2 ≤ (0 : ℕ) ∧ ¬ ¬ 0 ≤ (2 : ℕ)
  decide

example : ∃ P : Preference ℕ, P.R 2 2 ∧ P.R 2 0 ∧ ¬ P.R 0 2 := by
  obtain ⟨P, hP, _, _⟩ := Preference.weak_order_strict_total_order.2 descending
  refine ⟨P, ?_⟩
  rw [hP 2 2, hP 2 0, hP 0 2]
  change (2 = (2 : ℕ) ∨ 2 < 2) ∧ (2 = (0 : ℕ) ∨ 0 < 2) ∧ ¬ (0 = (2 : ℕ) ∨ 2 < 0)
  decide

private def emptyStrictOrder : StrictTotalOrder Empty where
  lt _ _ := False
  irrefl _ := id
  trans h _ := h
  total {a} := a.elim

example : ∃ P : Preference Empty, Std.Antisymm P.R ∧
    P.StrictPref = emptyStrictOrder.lt := by
  obtain ⟨P, _, hanti, hstrict⟩ := Preference.weak_order_strict_total_order.2 emptyStrictOrder
  exact ⟨P, hanti, hstrict⟩
