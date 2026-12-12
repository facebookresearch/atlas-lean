/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.HalfEFXSubadditive
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for one-half EFX allocations with subadditive valuations

`capped`: two agents who value any set of goods by its size capped at `2`, a monotone and
subadditive valuation that is not additive. With four goods:
* the allocation `({0, 1, 2}, {3})` is `1/2`-EFX but not EFX: agent `1` values its bundle at `1`,
  and agent `0`'s bundle minus a good at `2`;
* giving every good to agent `0` is not `1/2`-EFX: agent `1` values its empty bundle at `0` and
  agent `0`'s bundle minus a good at `2`;
* the theorem gives a complete `1/2`-EFX allocation;
* the "not EFX" check goes through the realized `partialEFXPredicate`.
-/

namespace MathlibExtTest.GameTheory.FairDivision.HalfEFXSubadditive

open Finset
open scoped NNReal
open MathlibExt.GameTheory.FairDivision.PartialEFXAllocation
open MathlibExt.GameTheory.FairDivision.HalfEFXSubadditive

-- `min 2 (a + b) ≤ min 2 a + min 2 b` for nonnegative `a` and `b`.
theorem min_two_add_le (a b : ℝ≥0) : min 2 (a + b) ≤ min 2 a + min 2 b := by
  rcases le_total a 2 with ha | ha <;> rcases le_total b 2 with hb | hb
  · rw [min_eq_right ha, min_eq_right hb]
    exact min_le_right _ _
  · rw [min_eq_right ha, min_eq_left hb]
    exact (min_le_left _ _).trans le_add_self
  · rw [min_eq_left ha, min_eq_right hb]
    exact (min_le_left _ _).trans le_self_add
  · rw [min_eq_left ha, min_eq_left hb]
    exact (min_le_left _ _).trans le_self_add

-- Every agent values a set of goods by its size, capped at `2`.
def capped : ValuationProfile (Fin 2) (Fin 4) :=
  ⟨fun _ S => min 2 (S.card : ℝ≥0),
    ⟨fun _ _ _ h => min_le_min_left _ (Nat.cast_le.2 (card_le_card h)), fun _ => by simp⟩⟩

theorem capped_apply (i : Fin 2) (S : Finset (Fin 4)) : capped.val i S = min 2 (S.card : ℝ≥0) :=
  rfl

theorem capped_subadditive (i : Fin 2) (S T : Finset (Fin 4)) :
    capped.val i (S ∪ T) ≤ capped.val i S + capped.val i T := by
  simp only [capped_apply]
  calc min 2 ((S ∪ T).card : ℝ≥0) ≤ min 2 ((S.card : ℝ≥0) + T.card) :=
        min_le_min_left _ (by exact_mod_cast card_union_le S T)
    _ ≤ min 2 (S.card : ℝ≥0) + min 2 (T.card : ℝ≥0) := min_two_add_le _ _

-- `({0, 1, 2}, {3})`.
def split : PartialAllocation (Fin 2) (Fin 4) :=
  ⟨fun i => if i = 0 then {0, 1, 2} else {3}, fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all⟩

-- Every good to agent `0`.
def hoard : PartialAllocation (Fin 2) (Fin 4) :=
  ⟨fun i => if i = 0 then univ else ∅, fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all⟩

theorem isApproxEFX_split : IsApproxEFX capped split (1 / 2) := by
  refine ⟨by norm_num, by norm_num, fun i j g hg => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [split] at hg <;> rcases hg with rfl | rfl | rfl <;>
    simp [split, capped_apply]

theorem not_efx_split :
    ¬ (partialEFXPredicate capped split).val := by
  rw [(partialEFXPredicate capped split).property]
  intro h
  have := h 1 0 0 (by simp [split])
  simp [split, capped_apply] at this

theorem not_isApproxEFX_hoard : ¬ IsApproxEFX capped hoard (1 / 2) := by
  rintro ⟨-, -, h⟩
  have := h 1 0 0 (by simp [hoard])
  simp [hoard, capped_apply] at this

example : ∃ X : PartialAllocation (Fin 2) (Fin 4), IsComplete X ∧ IsApproxEFX capped X (1 / 2) :=
  exists_isComplete_isApproxEFX_half capped capped_subadditive

end MathlibExtTest.GameTheory.FairDivision.HalfEFXSubadditive
