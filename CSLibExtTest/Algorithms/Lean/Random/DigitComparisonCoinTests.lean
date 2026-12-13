/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.DigitComparisonCoin

/-!
# Tests for the digit-comparison coin

* The tree stops at the first mismatch with the digit there, and runs on while the bits agree.
* For the digits `1, 0, 0, …` of `ρ = 1/2`, it outputs each value with probability `1/2`.
* For all digits `1` (`ρ = 1`), it outputs `true` with probability `1` and `false` with
  probability `0`.
* It reads `2` bits on average, and the linear costs `w n = n` have a finite expected total.
-/

open Cslib.Algorithms.Lean.Sampling MeasureTheory
open scoped ENNReal NNReal

namespace CSLibExtTest.Algorithms.Lean.Random.DigitComparisonCoin

-- The digits of `1/2`: `1, 0, 0, …`.
private def halfDigits : ℕ → Bool := fun i => i == 0

example : digitCompare halfDigits [] = none := rfl
example : digitCompare halfDigits [true, false, false] = none := rfl
example : digitCompare halfDigits [false] = some true := rfl
example : digitCompare halfDigits [true, true] = some false := rfl
example : digitCompare halfDigits [true, false, true, false] = some false := rfl

private theorem hasSum_halfDigits :
    HasSum (fun i => if halfDigits i then (1 / 2 : ℝ≥0) ^ (i + 1) else 0) (1 / 2) := by
  have h : (fun i => if halfDigits i then (1 / 2 : ℝ≥0) ^ (i + 1) else 0) =
      fun i => if i = 0 then (1 / 2 : ℝ≥0) else 0 := by
    funext i
    rcases i with _ | i <;> simp [halfDigits]
  rw [h]
  exact hasSum_ite_eq 0 _

example : (digitComparisonTree halfDigits).outputMass fairBias true = 2⁻¹ := by
  rw [(digitComparisonTree_spec _ _ hasSum_halfDigits).1.1]
  simp [one_div, ENNReal.coe_inv two_ne_zero]

example : (digitComparisonTree halfDigits).outputMass fairBias false = 2⁻¹ := by
  rw [(digitComparisonTree_spec _ _ hasSum_halfDigits).1.2]
  simp only [one_div, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, ENNReal.one_sub_inv_two]

-- All digits `1`, for `ρ = 1`.
private theorem hasSum_ones :
    HasSum (fun i => if (fun _ => true) i then (1 / 2 : ℝ≥0) ^ (i + 1) else 0) 1 := by
  rw [← NNReal.hasSum_coe]
  have h := hasSum_geometric_two' (1 : ℝ)
  convert h using 1
  · funext i
    simp only [ite_true, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [div_pow, one_pow, pow_succ]
    ring
  · simp

example : (digitComparisonTree fun _ => true).outputMass fairBias false = 0 := by
  rw [(digitComparisonTree_spec _ _ hasSum_ones).1.2]
  simp

example : ∫⁻ bits, ((digitComparisonTree halfDigits).stopTime bits : ℝ≥0∞)
    ∂DDGTree.coinStream fairBias = 2 :=
  (digitComparisonTree_spec _ _ hasSum_halfDigits).2.2.1

example : (digitComparisonTree halfDigits).expectedCost fairBias (fun n => n) ≠ ⊤ :=
  ((digitComparisonTree_spec _ _ hasSum_halfDigits).2.2.2 _).2 ⟨1, 1, fun n => by simp⟩

end CSLibExtTest.Algorithms.Lean.Random.DigitComparisonCoin
