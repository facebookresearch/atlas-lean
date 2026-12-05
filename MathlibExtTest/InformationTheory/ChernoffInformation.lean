/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ChernoffInformation
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Tests for the Chernoff information of finite distributions
-/

@[expose] public section

namespace MathlibExtTest.InformationTheory.ChernoffInformation

open MathlibExt.InformationTheory
open MathlibExt.Quantum.ClassicalFuchsVanDeGraaf (bhattacharyyaCoeff)

/-- `√(1/4 · (1 - 1/4)) = √3 / 4`. -/
theorem sqrt_three_sixteenths : √((1 / 4 : ℝ) * (1 - 1 / 4)) = √3 / 4 := by
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), div_mul_div_comm,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The Bernoulli mass vector at `θ = 1/4`. -/
example : bernoulliMass (1 / 4) true = 1 / 4 ∧ bernoulliMass (1 / 4) false = 3 / 4 := by
  norm_num [bernoulliMass]

/-- The Chernoff coefficient at `τ = 0` is the total mass of the second vector. -/
example : chernoffCoeff (bernoulliMass (1 / 4)) (bernoulliMass (3 / 4)) 0 = 1 := by
  norm_num [chernoffCoeff, bernoulliMass, Fintype.sum_bool]

/-- The Chernoff coefficient at `τ = 1` is the total mass of the first vector. -/
example : chernoffCoeff (bernoulliMass (1 / 4)) (bernoulliMass (3 / 4)) 1 = 1 := by
  norm_num [chernoffCoeff, bernoulliMass, Fintype.sum_bool]

/-- At `τ = 1/2` the Chernoff coefficient of Bernoulli(`1/4`) and Bernoulli(`3/4`) is
`2 √(3/16) = √3 / 2`. -/
example : chernoffCoeff (bernoulliMass (1 / 4)) (bernoulliMass (3 / 4)) (1 / 2) = √3 / 2 := by
  rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num,
    chernoffCoeff_half (fun b => by cases b <;> norm_num [bernoulliMass]),
    bhattacharyyaCoeff_bernoulliMass, sqrt_three_sixteenths]
  ring

/-- The exchanged-pair symmetry `τ ↦ 1 - τ` at `τ = 1/3`. -/
example : chernoffCoeff (bernoulliMass (1 / 4)) (bernoulliMass (1 - 1 / 4)) (1 - 1 / 3) =
    chernoffCoeff (bernoulliMass (1 / 4)) (bernoulliMass (1 - 1 / 4)) (1 / 3) :=
  chernoffCoeff_one_sub_of_swap ⟨fun b => !b, fun b => !b, Bool.not_not, Bool.not_not⟩
    (fun b => by cases b <;> norm_num [bernoulliMass])
    (fun b => by cases b <;> norm_num [bernoulliMass]) _

/-- The Bhattacharyya coefficient is at most the Chernoff coefficient. -/
example : √3 / 2 ≤ chernoffCoeff (bernoulliMass (1 / 4)) (bernoulliMass (1 - 1 / 4)) (1 / 5) := by
  have h := bhattacharyyaCoeff_le_chernoffCoeff_of_swap (P := bernoulliMass (1 / 4))
    (Q := bernoulliMass (1 - 1 / 4))
    (fun b => by cases b <;> norm_num [bernoulliMass])
    (fun b => by cases b <;> norm_num [bernoulliMass])
    ⟨fun b => !b, fun b => !b, Bool.not_not, Bool.not_not⟩
    (fun b => by cases b <;> norm_num [bernoulliMass])
    (fun b => by cases b <;> norm_num [bernoulliMass]) (1 / 5)
  rw [bhattacharyyaCoeff_bernoulliMass, sqrt_three_sixteenths] at h
  linarith

/-- The Chernoff information of a vector with itself is `0` (here Bernoulli(`1/3`)). -/
example : chernoffInformation (bernoulliMass (1 / 3)) (bernoulliMass (1 / 3)) = 0 := by
  have hP : ∀ b, 0 ≤ bernoulliMass (1 / 3) b := fun b => by
    cases b <;> norm_num [bernoulliMass]
  have hB : bhattacharyyaCoeff (bernoulliMass (1 / 3)) (bernoulliMass (1 / 3)) = 1 := by
    simp only [bhattacharyyaCoeff, Fintype.sum_bool, Real.sqrt_mul_self (hP _)]
    norm_num [bernoulliMass]
  rw [chernoffInformation_eq_of_swap hP hP (Equiv.refl Bool) (fun _ => rfl) (fun _ => rfl)
    (by rw [hB]; norm_num), hB, Real.log_one, neg_zero]

/-- The Chernoff information of Bernoulli(`1/4`) and Bernoulli(`3/4`) is
`KL(1/2 ‖ 1/4) = -log (√3 / 2)`. -/
example : chernoffInformation (bernoulliMass (1 / 4)) (bernoulliMass (1 - 1 / 4)) =
    -Real.log (√3 / 2) := by
  rw [chernoffInformation_bernoulliMass (by norm_num) (by norm_num),
    bernoulliKL_half_eq (by norm_num) (by norm_num), sqrt_three_sixteenths]
  ring_nf

/-- The exponential form of the same value. -/
example : Real.exp (-chernoffInformation (bernoulliMass (1 / 4)) (bernoulliMass (1 - 1 / 4))) =
    √3 / 2 := by
  rw [exp_neg_chernoffInformation_eq_of_swap
      (fun b => by cases b <;> norm_num [bernoulliMass])
      (fun b => by cases b <;> norm_num [bernoulliMass])
      ⟨fun b => !b, fun b => !b, Bool.not_not, Bool.not_not⟩
      (fun b => by cases b <;> norm_num [bernoulliMass])
      (fun b => by cases b <;> norm_num [bernoulliMass])
      (by rw [bhattacharyyaCoeff_bernoulliMass, sqrt_three_sixteenths]; positivity),
    bhattacharyyaCoeff_bernoulliMass, sqrt_three_sixteenths]
  ring

/-- `KL(1/2 ‖ 1/2) = 0`. -/
example : bernoulliKL (1 / 2) (1 / 2) = 0 := by
  norm_num [bernoulliKL]

/-- `KL(1 ‖ 1/2) = log 2`. -/
example : bernoulliKL 1 (1 / 2) = Real.log 2 := by
  norm_num [bernoulliKL]

/-- `exp (-KL(1/2 ‖ 1/4)) = √3 / 2`. -/
example : Real.exp (-bernoulliKL (1 / 2) (1 / 4)) = √3 / 2 := by
  rw [exp_neg_bernoulliKL_half (by norm_num) (by norm_num), sqrt_three_sixteenths]
  ring

/-- `KL(1/2 ‖ 1/4)` is positive. -/
example : 0 < bernoulliKL (1 / 2) (1 / 4) :=
  bernoulliKL_half_pos (by norm_num) (by norm_num) (by norm_num)

end MathlibExtTest.InformationTheory.ChernoffInformation

end
