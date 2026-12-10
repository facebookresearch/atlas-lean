/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.KLUCB.OptimalTail

/-!
# Tail sums on Bernoulli reward stacks: tests

* Fair coin, two entries: exactly one success has probability `1/2`, and the expected number of
  successes is `1`.
* Arm with success probability `3/4`, level `1/2`: the weighted lower deviations at lengths `1`
  and `2` are integrable, so their expectations add; at length `1` the expectation is positive
  and at most `2 e^{-d(1/2, 3/4)}`, so the bounded partial sums have a positive bound.
* Fair coin: Bernoulli sub-Gaussianity gives `(e^{1/2} + e^{-1/2}) / 2 ≤ e^{1/8}`.
* Arm with success probability `1/4`, level `1/2`, two entries: the overshoot has probability
  `1/16`, at most `e^{-1/4}`, so the bounded partial sums have a bound at least `1/16`.
-/

namespace CSLibExtTest.MachineLearning.KLUCB

open MeasureTheory Finset
open Cslib.MachineLearning.KLUCB
open MathlibExt.InformationTheory (binaryRelativeEntropy)

/-- The probability `1/2`. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- A single fair arm. -/
noncomputable def fairArm : Fin 1 → unitInterval := fun _ ↦ half

/-- A single arm with success probability `3/4`. -/
noncomputable def threeQuarters : Fin 1 → unitInterval :=
  fun _ ↦ ⟨3 / 4, by norm_num, by norm_num⟩

/-- A single arm with success probability `1/4`. -/
noncomputable def quarterArm : Fin 1 → unitInterval :=
  fun _ ↦ ⟨1 / 4, by norm_num, by norm_num⟩

/-! ## The number of successes: `measureReal_stackHits_eq`, `integral_comp_stackHits` -/

/-- Fair coin, two entries: exactly one success has probability `2 · (1/2) · (1/2) = 1/2`. -/
example : (Cslib.MachineLearning.UCB.stackLaw (bernoulliBandit fairArm)).real
    {x | stackHits 0 2 x = 1} = 1 / 2 := by
  rw [measureReal_stackHits_eq]
  norm_num [fairArm, half]

/-- Fair coin, two entries: the expected number of successes is `1`. -/
example : ∫ x, (stackHits 0 2 x : ℝ)
    ∂Cslib.MachineLearning.UCB.stackLaw (bernoulliBandit fairArm) = 1 := by
  rw [integral_comp_stackHits _ 0 2 fun m ↦ (m : ℝ)]
  norm_num [sum_range_succ, fairArm, half]

/-! ## Below the success probability -/

/-- The weight `1{p̂_s ≤ 1/2} e^{s d(p̂_s, 1/2)}` on the stack of arm `0`. -/
noncomputable def weight (s : ℕ) (x : ℕ → Fin 1 → ℝ) : ℝ :=
  if stackRate 0 s x ≤ half then
    Real.exp (s * (binaryRelativeEntropy (stackRate 0 s x) half).toReal) else 0

theorem half_lt_threeQuarters : half < threeQuarters 0 :=
  Subtype.coe_lt_coe.mp (by norm_num [half, threeQuarters])

theorem threeQuarters_ne_one : threeQuarters 0 ≠ 1 := fun h ↦ by
  have := congrArg Subtype.val h
  norm_num [threeQuarters] at this

/-- `integrable_exp_binaryRelativeEntropy_stackRate`: the weights at lengths `1` and `2` are
integrable, so the expectation of their sum is the sum of their expectations. -/
example : ∫ x, (weight 1 x + weight 2 x)
      ∂Cslib.MachineLearning.UCB.stackLaw (bernoulliBandit threeQuarters) =
    ∫ x, weight 1 x ∂Cslib.MachineLearning.UCB.stackLaw (bernoulliBandit threeQuarters) +
      ∫ x, weight 2 x ∂Cslib.MachineLearning.UCB.stackLaw (bernoulliBandit threeQuarters) :=
  integral_add (integrable_exp_binaryRelativeEntropy_stackRate threeQuarters 0 half 1)
    (integrable_exp_binaryRelativeEntropy_stackRate threeQuarters 0 half 2)

/-- At length `1` the weight has positive expectation: the first entry fails with probability
`1/4`, and then `p̂_1 = 0 ≤ 1/2`. -/
theorem integral_weight_one_pos :
    0 < ∫ x, weight 1 x ∂Cslib.MachineLearning.UCB.stackLaw (bernoulliBandit threeQuarters) := by
  have h := integral_comp_stackHits threeQuarters 0 1 fun m ↦ if ofCounts m 1 ≤ half then
    Real.exp ((1 : ℕ) * (binaryRelativeEntropy (ofCounts m 1) half).toReal) else 0
  have h0 : ofCounts 0 1 ≤ half := by
    rw [← Subtype.coe_le_coe, coe_ofCounts (Nat.zero_le 1)]
    norm_num [half]
  refine lt_of_lt_of_le ?_ (le_of_eq h.symm)
  simp only [sum_range_succ, sum_range_zero]
  rw [ite_eq_left h0]
  norm_num [threeQuarters]
  positivity

/-- `integral_exp_binaryRelativeEntropy_stackRate_le` at length `1`: the expectation is positive
and at most `2 e^{-d(1/2, 3/4)}`. -/
example :
    0 < ∫ x, weight 1 x ∂Cslib.MachineLearning.UCB.stackLaw (bernoulliBandit threeQuarters) ∧
      ∫ x, weight 1 x ∂Cslib.MachineLearning.UCB.stackLaw (bernoulliBandit threeQuarters) ≤
        ((1 : ℕ) + 1) * Real.exp (-(binaryRelativeEntropy half (threeQuarters 0)).toReal) ^ 1 :=
  ⟨integral_weight_one_pos, integral_exp_binaryRelativeEntropy_stackRate_le
    half_lt_threeQuarters threeQuarters_ne_one le_rfl⟩

/-- `exists_sum_integral_exp_binaryRelativeEntropy_stackRate_le`: the partial sums of the
expected weights are bounded, and every bound is positive. -/
example : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∑ s ∈ Icc 1 n,
    ∫ x, weight s x ∂Cslib.MachineLearning.UCB.stackLaw (bernoulliBandit threeQuarters) ≤ C := by
  obtain ⟨C, hC⟩ :=
    exists_sum_integral_exp_binaryRelativeEntropy_stackRate_le half_lt_threeQuarters
      threeQuarters_ne_one
  refine ⟨C, lt_of_lt_of_le integral_weight_one_pos ?_, hC⟩
  have h1 := hC 1
  rw [Icc_self, sum_singleton] at h1
  exact h1

/-! ## Above the success probability -/

/-- `hasSubgaussianMGF_bernoulliBandit` for the fair coin at `t = 1`:
`(e^{1/2} + e^{-1/2}) / 2 ≤ e^{1/8}`. -/
example : (Real.exp (1 / 2) + Real.exp (-(1 / 2))) / 2 ≤ Real.exp (1 / 8) := by
  have h := (hasSubgaussianMGF_bernoulliBandit fairArm 0).mgf_le 1
  rw [ProbabilityTheory.mgf, law_bernoulliBandit, mean_bernoulliBandit,
    ProbabilityTheory.integral_bernoulliMeasure] at h
  push_cast at h
  norm_num [fairArm, half] at h ⊢
  linarith

theorem quarter_lt_half : quarterArm 0 < half :=
  Subtype.coe_lt_coe.mp (by norm_num [half, quarterArm])

/-- Arm with success probability `1/4`, two entries: `p̂_2 > 1/2` exactly when both entries are
successes, which has probability `1/16`. -/
theorem measureReal_half_lt_stackRate_two :
    (Cslib.MachineLearning.UCB.stackLaw (bernoulliBandit quarterArm)).real
      {x | half < stackRate 0 2 x} = 1 / 16 := by
  have key : {x : ℕ → Fin 1 → ℝ | half < stackRate 0 2 x} = {x | stackHits 0 2 x = 2} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    have hS := stackHits_le 0 2 x
    have hc : ((stackRate 0 2 x : unitInterval) : ℝ) = (stackHits 0 2 x : ℝ) / 2 := by
      rw [stackRate, coe_ofCounts hS, Nat.cast_ofNat]
    rw [← Subtype.coe_lt_coe, hc]
    change (1 / 2 : ℝ) < _ ↔ _
    constructor
    · intro h
      have h1 : (1 : ℝ) < stackHits 0 2 x := by linarith
      have h2 : 1 < stackHits 0 2 x := by exact_mod_cast h1
      omega
    · intro h
      rw [h]
      norm_num
  rw [key, measureReal_stackHits_eq]
  norm_num [quarterArm]

/-- `measureReal_lt_stackRate_le` at length `2`: the overshoot probability `1/16` is at most
`e^{-2 · 2 · (1/2 - 1/4)^2} = e^{-1/4}`. -/
example : (1 : ℝ) / 16 ≤
    Real.exp (-(2 * (((half : unitInterval) : ℝ) - (quarterArm 0 : ℝ)) ^ 2)) ^ 2 :=
  measureReal_half_lt_stackRate_two.symm.le.trans
    (measureReal_lt_stackRate_le quarterArm 0 quarter_lt_half (by norm_num))

/-- `exists_sum_measureReal_lt_stackRate_le`: the partial sums of the overshoot probabilities are
bounded, and every bound is at least `1/16`. -/
example : ∃ C : ℝ, 1 / 16 ≤ C ∧ ∀ n : ℕ, ∑ s ∈ Icc 1 n,
    (Cslib.MachineLearning.UCB.stackLaw (bernoulliBandit quarterArm)).real
      {x | half < stackRate 0 s x} ≤ C := by
  obtain ⟨C, hC⟩ := exists_sum_measureReal_lt_stackRate_le quarterArm 0 quarter_lt_half
  refine ⟨C, le_trans ?_ (hC 2), hC⟩
  rw [← measureReal_half_lt_stackRate_two]
  exact single_le_sum (f := fun s ↦ (Cslib.MachineLearning.UCB.stackLaw
      (bernoulliBandit quarterArm)).real {x | half < stackRate 0 s x})
    (fun _ _ ↦ measureReal_nonneg) (by simp)

/-! ## Axioms (beside the examples above) -/

/--
info: 'Cslib.MachineLearning.KLUCB.measureReal_stackHits_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measureReal_stackHits_eq

/--
info: 'Cslib.MachineLearning.KLUCB.integral_comp_stackHits'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_comp_stackHits

/--
info: 'Cslib.MachineLearning.KLUCB.integrable_exp_binaryRelativeEntropy_stackRate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrable_exp_binaryRelativeEntropy_stackRate

/--
info: 'Cslib.MachineLearning.KLUCB.integral_exp_binaryRelativeEntropy_stackRate_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_exp_binaryRelativeEntropy_stackRate_le

/--
info: 'Cslib.MachineLearning.KLUCB.exists_sum_integral_exp_binaryRelativeEntropy_stackRate_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_sum_integral_exp_binaryRelativeEntropy_stackRate_le

/--
info: 'Cslib.MachineLearning.KLUCB.hasSubgaussianMGF_bernoulliBandit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasSubgaussianMGF_bernoulliBandit

/--
info: 'Cslib.MachineLearning.KLUCB.measureReal_lt_stackRate_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measureReal_lt_stackRate_le

/--
info: 'Cslib.MachineLearning.KLUCB.exists_sum_measureReal_lt_stackRate_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_sum_measureReal_lt_stackRate_le

end CSLibExtTest.MachineLearning.KLUCB
