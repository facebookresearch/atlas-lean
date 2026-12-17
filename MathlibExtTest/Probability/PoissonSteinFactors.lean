/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PoissonSteinFactors
import Mathlib.Tactic.NormNum

/-! # Sharpness at the initial jump and the square-root branch at a large mean -/

namespace MathlibExtTest.PoissonSteinFactors

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted
open scoped NNReal

-- The indicator of zero attains the stated first-difference constant at w = 0.
example (z : ℝ≥0) (hz : 0 < z) :
    let h : ℕ → ℝ := ({0} : Set ℕ).indicator (fun _ => 1)
    let f := steinSol z (fun v => h v - poissonMean z h)
    |f 1 - f 0| = (1 - Real.exp (-(z : ℝ))) / z := by
  classical
  intro h f
  have mean : poissonMean z h = poissonProb z 0 :=
    integral_indicator_one (measurableSet_singleton 0)
  have a : poissonProb z 0 = Real.exp (-(z : ℝ)) := by
    simp [poissonProb, poissonMeasure_real_singleton]
  have zp : (0 : ℝ) < z := hz
  have non : 0 ≤ 1 - Real.exp (-(z : ℝ)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  dsimp only [f]; rw [steinSol, steinSol, sub_zero, Finset.sum_range_one, mean, a]
  have value : h 0 = 1 := by simp [h]
  rw [value]
  have id : -(z : ℝ)⁻¹ * (Real.exp (-(z : ℝ)))⁻¹ *
      ((1 - Real.exp (-(z : ℝ))) * Real.exp (-(z : ℝ))) = -((1 - Real.exp (-(z : ℝ))) / z) := by
    field_simp
  rw [id, abs_neg, abs_of_nonneg (div_nonneg non zp.le)]

-- At the next cut, the indicator of one also attains the first-difference bound.
example :
    let h : ℕ → ℝ := ({1} : Set ℕ).indicator (fun _ => 1)
    let f := steinSol 1 (fun v => h v - poissonMean 1 h)
    f 1 - f 2 = 1 - Real.exp (-1) := by
  classical
  intro h f
  have mean : poissonMean 1 h = poissonProb 1 1 :=
    integral_indicator_one (measurableSet_singleton 1)
  have v₀ : h 0 = 0 := by simp [h]
  have v₁ : h 1 = 1 := by simp [h]
  have atom (i : ℕ) (hi : i ≤ 1) : poissonProb 1 i = Real.exp (-1) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;>
      norm_num [poissonProb, poissonMeasure_real_singleton]
  dsimp only [f]; simp only [steinSol, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    v₀, v₁, mean, atom 0 (by decide), atom 1 (by decide), NNReal.coe_one, inv_one]
  field_simp; ring

-- A test taking three distinct values in [0,1], not an event indicator. At mean nine
-- the amplitude uses 1.4 / 3, while the first difference keeps its exponential factor.
private noncomputable def threeValues (i : ℕ) : ℝ :=
  if i = 0 then 0 else if Even i then 3 / 4 else 1 / 4

example (w : ℕ) :
    let f := steinSol 9 (fun v => threeValues v - poissonMean 9 threeValues)
    |f (w + 1) - f w| ≤ (1 - Real.exp (-9)) / 9 ∧ |f w| ≤ 7 / 15 := by
  intro f
  have hh (i) : threeValues i ∈ Set.Icc (0 : ℝ) 1 := by
    unfold threeValues; split_ifs <;> constructor <;> norm_num
  have b := steinSol_bounds 9 (by norm_num) threeValues hh w
  have root : Real.sqrt (9 : ℝ) = 3 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  constructor
  · simpa using b.1
  · have c := b.2.trans (min_le_right ..)
    norm_num [root] at c
    exact c

end MathlibExtTest.PoissonSteinFactors
