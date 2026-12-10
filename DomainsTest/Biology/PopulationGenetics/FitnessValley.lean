/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.FitnessValley

/-! Tests for the success probability of a mutant lineage in a fitness valley:

* non-vacuity of `IsFitnessValley`: a two-step valley with a neutral intermediate, and a
  three-step valley with deleterious intermediates;
* `p_K = pK`, and two exact values of `p_1` from Eq. (12): `(√5 - 1) / 2` for a neutral
  intermediate with `μ_1 p_2 = 1`, and `√2 - 1` for `δ_1 = 1 / 2` and `μ_1 p_2 = 1 / 2`;
* the hypotheses of the two regimes of Eq. (15) hold in concrete cases: a neutral intermediate
  with `μ_1 = p_2 = 1 / 100` and `η = 1 / 100`, which gives `0.99⁴ / 100 ≤ p_1 ≤ 1 / 100`, and a
  deleterious one with `δ_1 = 1 / 2`, `μ_1 = p_2 = 1 / 100` and `η = 1 / 25`, which gives
  `(24 / 25) / 5000 ≤ p_1 ≤ 1 / 5000`.
-/

open Set Real

namespace DomainsTest.Biology.PopulationGenetics.FitnessValley

open Domains.Biology.PopulationGenetics.FitnessValley

/-- A two-step valley (`K = 2`) with a neutral intermediate (`δ_1 = 0`), mutation rate `2` and
`p_2 = 1 / 2`. -/
theorem isFitnessValley_neutral : IsFitnessValley 2 (fun _ ↦ 0) (fun _ ↦ 2) (1 / 2) where
  two_le := le_rfl
  delta_nonneg _ _ _ := le_rfl
  delta_lt_one _ _ _ := zero_lt_one
  mu_nonneg _ _ _ := zero_le_two
  pK_nonneg := by norm_num
  pK_le_one := by norm_num

/-- A three-step valley (`K = 3`) with deleterious intermediates (`δ_k = 1 / 2`), mutation rates
`1 / 10` and `p_3 = 1 / 20`. -/
theorem isFitnessValley_deleterious :
    IsFitnessValley 3 (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 10) (1 / 20) where
  two_le := by norm_num
  delta_nonneg _ _ _ := by norm_num
  delta_lt_one _ _ _ := by norm_num
  mu_nonneg _ _ _ := by norm_num
  pK_nonneg := by norm_num
  pK_le_one := by norm_num

/-- `p_K = pK`. -/
example : successProb 3 (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 10) (1 / 20) 3 = 1 / 20 :=
  successProb_of_le le_rfl

/-- A neutral intermediate with `μ_1 p_2 = 2 · 1 / 2 = 1`: `p_1 = (√5 - 1) / 2`, the positive root
of `x² + x - 1`. -/
example : successProb 2 (fun _ ↦ 0) (fun _ ↦ 2) (1 / 2) 1 = (√5 - 1) / 2 := by
  have h := (successProb_eq_and_bounds isFitnessValley_neutral).1 1 le_rfl one_lt_two
  have h2 : successProb 2 (fun _ ↦ 0) (fun _ ↦ 2) (1 / 2) 2 = 1 / 2 := successProb_of_le le_rfl
  simp only [h2] at h
  rw [h.1]
  norm_num
  ring

/-- `δ_1 = 1 / 2` and `μ_1 p_2 = 1 · 1 / 2`: `p_1 = √2 - 1`, the positive root of
`x² / 2 + x - 1 / 2`. -/
example : successProb 2 (fun _ ↦ 1 / 2) (fun _ ↦ 1) (1 / 2) 1 = √2 - 1 := by
  have hV : IsFitnessValley 2 (fun _ ↦ 1 / 2) (fun _ ↦ 1) (1 / 2) :=
    { two_le := le_rfl, delta_nonneg := fun _ _ _ ↦ by norm_num,
      delta_lt_one := fun _ _ _ ↦ by norm_num, mu_nonneg := fun _ _ _ ↦ zero_le_one,
      pK_nonneg := by norm_num, pK_le_one := by norm_num }
  have h := (successProb_eq_and_bounds hV).1 1 le_rfl one_lt_two
  have h2 : successProb 2 (fun _ ↦ 1 / 2) (fun _ ↦ 1) (1 / 2) 2 = 1 / 2 :=
    successProb_of_le le_rfl
  simp only [h2] at h
  rw [h.1]
  norm_num
  ring

/-- **The effectively neutral regime holds in a concrete case**: `K = 2`, `δ_1 = 0`,
`μ_1 = p_2 = 1 / 100`, so `√(μ_1 p_2) = 1 / 100`, and `η = 1 / 100`; then
`0.99⁴ / 100 ≤ p_1 ≤ 1 / 100`. -/
example : (99 / 100 : ℝ) ^ 4 * (1 / 100) ≤ successProb 2 (fun _ ↦ 0) (fun _ ↦ 1 / 100) (1 / 100) 1 ∧
    successProb 2 (fun _ ↦ 0) (fun _ ↦ 1 / 100) (1 / 100) 1 ≤ 1 / 100 := by
  have hV : IsFitnessValley 2 (fun _ ↦ 0) (fun _ ↦ 1 / 100) (1 / 100) :=
    { two_le := le_rfl, delta_nonneg := fun _ _ _ ↦ le_rfl,
      delta_lt_one := fun _ _ _ ↦ zero_lt_one, mu_nonneg := fun _ _ _ ↦ by norm_num,
      pK_nonneg := by norm_num, pK_le_one := by norm_num }
  have h2 : successProb 2 (fun _ ↦ 0) (fun _ ↦ 1 / 100) (1 / 100) 2 = 1 / 100 :=
    successProb_of_le le_rfl
  have hs : √((1 / 100 : ℝ) * (1 / 100)) = 1 / 100 := by
    rw [Real.sqrt_mul_self (by norm_num)]
  have h := (successProb_eq_and_bounds hV).2.2.2.1 (1 / 100) (by norm_num) (by norm_num)
    (fun k hk hkK ↦ by
      obtain rfl : k = 1 := by omega
      simp only [h2, hs]
      norm_num)
  have hF : (1 / 100 : ℝ) ^ ((1 / 2 : ℝ) ^ (2 - 1)) *
      ∏ j ∈ Finset.Ico 1 2, (fun _ ↦ (1 / 100 : ℝ)) j ^ ((1 / 2 : ℝ) ^ j) = 1 / 100 := by
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, show Finset.Ico 1 2 = {1} from rfl,
      Finset.prod_singleton, pow_one, ← Real.mul_rpow (by norm_num) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul_self (by norm_num)]
  rw [hF] at h
  exact ⟨by linarith [h.1], h.2⟩

/-- **The strongly deleterious regime holds in a concrete case**: `K = 2`, `δ_1 = 1 / 2`,
`μ_1 = p_2 = 1 / 100`, so `2 √(μ_1 p_2) = 1 / 50 = η δ_1` for `η = 1 / 25`; then
`(24 / 25) / 5000 ≤ p_1 ≤ 1 / 5000`. -/
example : (24 / 25 : ℝ) * (1 / 5000) ≤
      successProb 2 (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 100) (1 / 100) 1 ∧
    successProb 2 (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 100) (1 / 100) 1 ≤ 1 / 5000 := by
  have hV : IsFitnessValley 2 (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 100) (1 / 100) :=
    { two_le := le_rfl, delta_nonneg := fun _ _ _ ↦ by norm_num,
      delta_lt_one := fun _ _ _ ↦ by norm_num, mu_nonneg := fun _ _ _ ↦ by norm_num,
      pK_nonneg := by norm_num, pK_le_one := by norm_num }
  have h2 : successProb 2 (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 100) (1 / 100) 2 = 1 / 100 :=
    successProb_of_le le_rfl
  have hs : √((1 / 100 : ℝ) * (1 / 100)) = 1 / 100 := by
    rw [Real.sqrt_mul_self (by norm_num)]
  have h := (successProb_eq_and_bounds hV).2.2.2.2.1 (1 / 25) (by norm_num) (by norm_num)
    (fun k hk hkK ↦ by
      obtain rfl : k = 1 := by omega
      simp only [h2, hs]
      norm_num)
  have hG : (1 / 100 : ℝ) * ∏ j ∈ Finset.Ico 1 2,
      (fun _ ↦ (1 / 100 : ℝ)) j / (fun _ ↦ (1 / 2 : ℝ)) j = 1 / 5000 := by
    rw [show Finset.Ico 1 2 = {1} from rfl, Finset.prod_singleton]
    norm_num
  rw [hG] at h
  obtain ⟨h1, h2⟩ := h
  norm_num at h1 h2 ⊢
  exact ⟨h1, h2⟩

end DomainsTest.Biology.PopulationGenetics.FitnessValley
