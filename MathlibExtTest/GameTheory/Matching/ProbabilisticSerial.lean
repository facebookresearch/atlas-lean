/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.ProbabilisticSerial
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the probabilistic serial mechanism with quotas

* For any supplies and preferences: the eating algorithm reaches time `1` after `|N|` steps, every
  agent eats one unit, and the outcome is a random assignment.
* One agent and two object types with one copy each: the agent eats his favorite type entirely, in
  one step.
* Two agents with the same preference and two types with one copy each: in the first step both eat
  the preferred type, which runs out at time `1/2`; in the second both eat the other type, until
  time `1`. Each agent gets half of each type.
-/

namespace MathlibExtTest.GameTheory.Matching.ProbabilisticSerial

open Finset MathlibExt.Order MathlibExt.GameTheory.Matching.RandomAssignment
open MathlibExt.GameTheory.Matching.ProbabilisticSerial

/-! ## The general properties -/

example {N A : Type*} [Fintype N] [Fintype A] [Nonempty N] (S : Supply N A)
    (pr : N → StrictTotalOrder A) :
    (eatingState S pr (Fintype.card N)).1 = 1 ∧ (∀ i, ∑ a, probabilisticSerial S pr i a = 1) ∧
      IsRandomAssignment S (probabilisticSerial S pr) :=
  ⟨((eatingState_card_and_isMechanism_probabilisticSerial S).1 pr inferInstance).1,
    (eatingState_card_and_isMechanism_probabilisticSerial S).2.1 pr,
    (eatingState_card_and_isMechanism_probabilisticSerial S).2.2 pr⟩

/-! ## Two types, one copy each -/

/-- One copy of each of two types, for one or two agents. -/
def unitSupply (N : Type*) [Fintype N] (h : Fintype.card N ≤ 2) : Supply N (Fin 2) where
  quota _ := 1
  quota_pos _ := Nat.one_pos
  card_le_sum := by simpa using h

/-- The preference that ranks type `0` above type `1`. -/
def pref0 : StrictTotalOrder (Fin 2) where
  lt b a := b = 0 ∧ a = 1
  irrefl a h := by rw [h.1] at h; exact absurd h.2 (by decide)
  trans h h' := ⟨h.1, h'.2⟩
  total {a b} h := by fin_cases a <;> fin_cases b <;> simp_all

-- With nothing exhausted, type `0` is the favorite of `pref0`.
theorem isFavorite_pref0_univ (a : Fin 2) : IsFavorite pref0 univ a ↔ a = 0 := by
  fin_cases a <;> simp [IsFavorite, pref0, Fin.forall_fin_two]

-- With type `0` exhausted, type `1` is the favorite of `pref0`.
theorem isFavorite_pref0_one (a : Fin 2) : IsFavorite pref0 {1} a ↔ a = 1 := by
  fin_cases a <;> simp [IsFavorite, pref0]

/-! ### One agent -/

/-- One copy of each of the two types, for one agent. -/
def S1 : Supply Unit (Fin 2) := unitSupply Unit (by simp)

/-- One agent who prefers type `0`. -/
def pr1 : Unit → StrictTotalOrder (Fin 2) := fun _ => pref0

theorem remaining_S1_zero : remaining S1 (0 : Unit → Fin 2 → ℝ) = univ := by
  ext a
  simp [remaining, S1, unitSupply]

theorem eaters_pr1_univ (a : Fin 2) : eaters pr1 univ a = if a = 0 then 1 else 0 := by
  classical
  unfold eaters
  fin_cases a <;> simp [pr1, isFavorite_pref0_univ]

theorem gaps_S1_zero : gaps S1 pr1 (0 : Unit → Fin 2 → ℝ) = {1} := by
  classical
  unfold gaps
  simp only [remaining_S1_zero]
  ext y
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_singleton, eaters_pr1_univ]
  constructor
  · rintro ⟨a, ha, rfl⟩
    fin_cases a
    · simp [S1, unitSupply]
    · simp at ha
  · rintro rfl
    exact ⟨0, by simp, by simp [S1, unitSupply]⟩

theorem stepLength_S1_zero : stepLength S1 pr1 0 (0 : Unit → Fin 2 → ℝ) = 1 := by
  unfold stepLength
  simp only [gaps_S1_zero, sub_zero, insert_eq_of_mem (mem_singleton_self (1 : ℝ)),
    min'_singleton]

-- The agent eats type `0` entirely, and the algorithm ends after its one step.
example : probabilisticSerial S1 pr1 () 0 = 1 ∧ probabilisticSerial S1 pr1 () 1 = 0 := by
  have h1 : probabilisticSerial S1 pr1 = (eatingStep S1 pr1 (0, 0)).2 := rfl
  rw [h1]
  simp only [eatingStep, remaining_S1_zero, stepLength_S1_zero, pr1, isFavorite_pref0_univ]
  norm_num

/-! ### Two agents with the same preference -/

/-- One copy of each of the two types, for two agents. -/
def S2 : Supply (Fin 2) (Fin 2) := unitSupply (Fin 2) (by simp)

/-- Two agents who prefer type `0`. -/
def pr2 : Fin 2 → StrictTotalOrder (Fin 2) := fun _ => pref0

/-- The amounts eaten after the first step: half of type `0` each. -/
noncomputable def P1 : Fin 2 → Fin 2 → ℝ := fun _ a => if a = 0 then 1 / 2 else 0

theorem remaining_S2_zero : remaining S2 (0 : Fin 2 → Fin 2 → ℝ) = univ := by
  ext a
  simp [remaining, S2, unitSupply]

theorem eaters_pr2_univ (a : Fin 2) : eaters pr2 univ a = if a = 0 then 2 else 0 := by
  classical
  unfold eaters
  fin_cases a <;> simp [pr2, isFavorite_pref0_univ]

theorem gaps_S2_zero : gaps S2 pr2 (0 : Fin 2 → Fin 2 → ℝ) = {1 / 2} := by
  classical
  unfold gaps
  simp only [remaining_S2_zero]
  ext y
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_singleton, eaters_pr2_univ]
  constructor
  · rintro ⟨a, ha, rfl⟩
    fin_cases a
    · simp [S2, unitSupply]
    · simp at ha
  · rintro rfl
    exact ⟨0, by simp, by simp [S2, unitSupply]⟩

theorem stepLength_S2_zero : stepLength S2 pr2 0 (0 : Fin 2 → Fin 2 → ℝ) = 1 / 2 := by
  unfold stepLength
  simp only [gaps_S2_zero, sub_zero]
  norm_num

-- In the first step both agents eat type `0`, which runs out at time `1/2`.
theorem eatingStep_S2_zero : eatingStep S2 pr2 (0, 0) = (1 / 2, P1) := by
  refine Prod.ext ?_ ?_
  · simp only [eatingStep, stepLength_S2_zero, zero_add]
  · funext i a
    simp only [eatingStep, remaining_S2_zero, stepLength_S2_zero, pr2, isFavorite_pref0_univ,
      Pi.zero_apply, zero_add, P1]

theorem remaining_S2_P1 : remaining S2 P1 = {1} := by
  ext a
  fin_cases a <;> simp [remaining, S2, unitSupply, P1]

theorem eaters_pr2_one (a : Fin 2) : eaters pr2 {1} a = if a = 1 then 2 else 0 := by
  classical
  unfold eaters
  fin_cases a <;> simp [pr2, isFavorite_pref0_one]

theorem gaps_S2_P1 : gaps S2 pr2 P1 = {1 / 2} := by
  classical
  unfold gaps
  simp only [remaining_S2_P1]
  ext y
  simp only [mem_image, mem_filter, mem_singleton, eaters_pr2_one]
  constructor
  · rintro ⟨a, ⟨rfl, -⟩, rfl⟩
    simp [S2, unitSupply, P1]
  · rintro rfl
    exact ⟨1, ⟨rfl, by simp⟩, by simp [S2, unitSupply, P1]⟩

theorem stepLength_S2_P1 : stepLength S2 pr2 (1 / 2) P1 = 1 / 2 := by
  unfold stepLength
  simp only [gaps_S2_P1]
  norm_num

-- In the second step both agents eat type `1` until time `1`: each gets half of each type.
example (i a : Fin 2) : probabilisticSerial S2 pr2 i a = 1 / 2 := by
  have h : probabilisticSerial S2 pr2 = (eatingStep S2 pr2 (eatingStep S2 pr2 (0, 0))).2 := rfl
  rw [h, eatingStep_S2_zero]
  simp only [eatingStep, remaining_S2_P1, stepLength_S2_P1, pr2, isFavorite_pref0_one, P1]
  fin_cases a <;> norm_num

end MathlibExtTest.GameTheory.Matching.ProbabilisticSerial
