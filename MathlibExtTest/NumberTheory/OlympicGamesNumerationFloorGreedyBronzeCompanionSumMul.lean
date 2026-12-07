/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.OlympicGamesNumerationFloorGreedyBronzeCompanionSumMul
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.NumberTheory.Rayleigh
import MathlibExt.NumberTheory.GreedyOddFibonacciFloor
import MathlibExt.NumberTheory.OddFibonacciGoldenRatio
import MathlibExt.NumberTheory.OddFibonacciRepresentation
import MathlibExt.NumberTheory.PellLucasSequence
import MathlibExt.NumberTheory.PellNumberSequence
import MathlibExt.NumberTheory.PellSilverRatio

/-!
# Tests for floors of greedy bronze sums

These examples apply the floor theorem to nonzero greedy digits in each of the three index
classes. The representation tests independently give digits for $3$ and $40$.

Source: Michael Fisher, Keith Hazen, and Craig Tennenhouse, *Olympic Games: Three Impartial
Games with Infinite Octal Codes*, INTEGERS 24 (2024), Article G3, Theorem 10 (1).
-/

namespace MathlibExtTest.NumberTheory.OlympicGamesNumerationFloorGreedyBronzeCompanionSumMul
public section

open Finset MetaMathlibExt
private def bronzeWeights (k : ℕ) : ℤ :=
  if k % 3 = 1 then lucasU bronzeLucasParams (2 * (k / 3) + 1)
  else if k % 3 = 2 then bronzeCompanionFirst (2 * (k / 3) + 2)
  else bronzeCompanionSecond (2 * (k / 3))
private def bronzeShiftedWeights (k : ℕ) : ℤ :=
  if k % 3 = 1 then bronzeCompanionSecond (2 * (k / 3) + 1)
  else if k % 3 = 2 then lucasU bronzeLucasParams (2 * (k / 3) + 2)
  else bronzeCompanionFirst (2 * (k / 3) + 1)

private theorem bronzeWeights_initial :
    bronzeWeights 1 = 1 ∧ bronzeWeights 2 = 4 ∧ bronzeWeights 3 = 7 ∧ bronzeWeights 4 = 10 := by
  simpa [lucasU_zero, lucasU_one] using bronze_companion_weights bronzeWeights (fun _ => rfl) 0

private theorem bronzeShiftedWeights_initial :
    bronzeShiftedWeights 2 = 3 ∧ bronzeShiftedWeights 3 = 13 ∧ bronzeShiftedWeights 4 = 23 := by
  have b₂ : lucasU bronzeLucasParams 2 = 3 := by
    rw [lucasU_bronzeLucasParams_add_two 0]
    norm_num [lucasU_zero, lucasU_one]
  have b₃ : lucasU bronzeLucasParams 3 = 10 := by
    rw [lucasU_bronzeLucasParams_add_two 1]
    norm_num [b₂, lucasU_one]
  norm_num [bronzeShiftedWeights, bronzeCompanionFirst_succ 2, bronzeCompanionSecond_succ 2, b₂, b₃]

private theorem small_intervals :
    Ico 1 1 = ∅ ∧ Ico 1 2 = {1} ∧ Ico 1 3 = {1, 2} ∧ Ico 1 4 = {1, 2, 3} ∧
      Icc 1 1 = {1} ∧ Icc 1 2 = {1, 2} ∧ Icc 1 3 = {1, 2, 3} ∧ Icc 1 4 = {1, 2, 3, 4} := by
  decide

/-- The greedy digits consisting of three copies of the first weight give floor `9`. -/
theorem floor_three_mul : ⌊(3 : ℝ) * ((3 + Real.sqrt 13) / 2)⌋ = 9 := by
  obtain ⟨w₁, w₂, _, _⟩ := bronzeWeights_initial
  obtain ⟨v₂, _, _⟩ := bronzeShiftedWeights_initial
  obtain ⟨s₁, s₂, _, _, u₁, _, _, _⟩ := small_intervals
  have h := floor_greedy_bronze_companion_sum_mul bronzeWeights bronzeShiftedWeights
    (fun _ => rfl) (fun _ => rfl) 1 (fun k => if k = 1 then 3 else 0) (by
      intro m hm hm'
      interval_cases m <;> norm_num [s₁, s₂, w₁, w₂])
  simpa [u₁, w₁, v₂] using h

/-- Two copies of the first weight and one of the second give floor `19`. -/
theorem floor_six_mul : ⌊(6 : ℝ) * ((3 + Real.sqrt 13) / 2)⌋ = 19 := by
  obtain ⟨w₁, w₂, w₃, _⟩ := bronzeWeights_initial
  obtain ⟨v₂, v₃, _⟩ := bronzeShiftedWeights_initial
  obtain ⟨s₁, s₂, s₃, _, _, u₂, _, _⟩ := small_intervals
  have h := floor_greedy_bronze_companion_sum_mul bronzeWeights bronzeShiftedWeights
    (fun _ => rfl) (fun _ => rfl) 2
    (fun k => if k = 1 then 2 else if k = 2 then 1 else 0) (by
      intro m hm hm'
      interval_cases m <;> norm_num [s₁, s₂, s₃, w₁, w₂, w₃, sum_insert])
  simpa [u₂, w₁, w₂, v₂, v₃, sum_insert] using h

/-- Two copies of the first weight and one of the third give floor `29`. -/
theorem floor_nine_mul : ⌊(9 : ℝ) * ((3 + Real.sqrt 13) / 2)⌋ = 29 := by
  obtain ⟨w₁, w₂, w₃, w₄⟩ := bronzeWeights_initial
  obtain ⟨v₂, _, v₄⟩ := bronzeShiftedWeights_initial
  obtain ⟨s₁, s₂, s₃, s₄, _, _, u₃, _⟩ := small_intervals
  have h := floor_greedy_bronze_companion_sum_mul bronzeWeights bronzeShiftedWeights
    (fun _ => rfl) (fun _ => rfl) 3
    (fun k => if k = 1 then 2 else if k = 3 then 1 else 0) (by
      intro m hm hm'
      interval_cases m <;> norm_num [s₁, s₂, s₃, s₄, w₁, w₂, w₃, w₄, sum_insert])
  simpa [u₃, w₁, w₃, v₂, v₄, sum_insert] using h

-- The first digit can reach three before the next weight becomes available.
example : let a : ℕ → ℕ := fun k => if k = 1 then 3 else 0
    bronzeWeights 1 ≤ 3 ∧ (3 : ℤ) < bronzeWeights 2 ∧
      (3 : ℤ) = ∑ k ∈ Icc 1 1, (a k : ℤ) * bronzeWeights k ∧
      a 1 = 3 ∧ a 2 = 0 ∧ a 3 = 0 := by
  obtain ⟨w₁, w₂, _, _⟩ := bronzeWeights_initial
  norm_num [w₁, w₂, small_intervals.2.2.2.2.1]

-- Four copies of weight 10 fit before weight 43. All other digits, including the
-- neighbors at distance one and three, are zero. Check an explicit witness.
example : let a : ℕ → ℕ := fun k => if k = 4 then 4 else 0
    bronzeWeights 4 ≤ 40 ∧ (40 : ℤ) < bronzeWeights 5 ∧
      (40 : ℤ) = ∑ k ∈ Icc 1 4, (a k : ℤ) * bronzeWeights k ∧
      (∀ k, 4 < k → a k = 0) ∧ a 1 ≤ 3 ∧ (a 1 = 3 → a 2 = 0 ∧ a 3 = 0) ∧
      (∀ k, 1 < k → (k % 3 = 1 → a k ≤ 4) ∧ (k % 3 ≠ 1 → a k ≤ 1)) ∧
      ∀ k, a k = 4 → a (k - 1) = 0 ∧ a (k + 1) = 0 ∧ a (k - 3) < 4 ∧ a (k + 3) < 4 := by
  dsimp only
  obtain ⟨w₁, w₂, w₃, w₄⟩ := bronzeWeights_initial
  have w₅ : bronzeWeights 5 = 43 := by
    have h := (bronze_companion_weights bronzeWeights (fun _ => rfl) 1).2.1
    have b₂ : lucasU bronzeLucasParams 2 = 3 := by
      rw [lucasU_bronzeLucasParams_add_two 0]
      norm_num [lucasU_zero, lucasU_one]
    have b₃ : lucasU bronzeLucasParams 3 = 10 := by
      rw [lucasU_bronzeLucasParams_add_two 1]
      norm_num [b₂, lucasU_one]
    norm_num [b₂, b₃] at h
    exact h
  refine ⟨by norm_num [w₄], by norm_num [w₅], ?_, ?_, by decide, by decide, ?_, ?_⟩
  · norm_num [small_intervals.2.2.2.2.2.2.2, w₁, w₂, w₃, w₄, sum_insert]
  · intro k hk
    simp [ne_of_gt hk]
  · intro k _
    by_cases hk : k = 4 <;> simp [hk]
  · intro k hk
    have he : k = 4 := by simpa using hk
    subst k
    decide

example : ∃ (n : ℕ) (a : ℕ → ℕ),
    bronzeWeights n ≤ 40 ∧ (40 : ℤ) < bronzeWeights (n + 1) ∧
      (40 : ℤ) = ∑ k ∈ Icc 1 n, (a k : ℤ) * bronzeWeights k := by
  obtain ⟨n, a, _, hlo, hhi, hsum, _⟩ :=
    exists_bronze_companion_representation bronzeWeights (fun _ => rfl) (t := 40) (by decide)
  exact ⟨n, a, hlo, hhi, hsum⟩

end

end MathlibExtTest.NumberTheory.OlympicGamesNumerationFloorGreedyBronzeCompanionSumMul
