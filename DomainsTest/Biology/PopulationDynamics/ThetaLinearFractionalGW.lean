/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.ThetaLinearFractionalGW
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Tactic.NormNum

/-! # Tests for the branching mechanism and the normalization of its transform -/

@[expose] public section

open ThetaLinearFractionalGW

-- At zero generations the reciprocal coordinate is unchanged, even when the slope is one.
example : 1 - (offspring 1 1 1 2)^[0] 0 = 1 := by norm_num

-- A critical homographic family survives two generations with probability one fifth.
example : 1 - (offspring 1 1 1 2)^[2] 0 = 1 / 5 := by
  rw [iterate_offspring_one (by norm_num) (by norm_num) 2 (by norm_num)]
  norm_num

-- The mean-one scale gives 4/5, not 6/7, at Laplace argument one for a=1/2 and b=2.
example : limitLaplace 1 (2 / (1 - 1 / 2)) 1 = 4 / 5 := by
  norm_num [limitLaplace]

open MathlibExt.Probability ProbabilityTheory Set MeasureTheory

-- A genuine critical offspring law: a geometric number of failures before a fair success.
example : HasOffspringPGF (geometricMeasure ⟨1 / 2, by constructor <;> norm_num⟩) 1 1 1 := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  change HasOffspringPGF (geometricMeasure p) 1 1 1
  have hp : p ≠ 0 := fun h => by
    have he := congrArg (fun q : unitInterval => (q : ℝ)) h
    norm_num [p] at he
  intro z hz
  rcases hz.2.eq_or_lt with rfl | hz'
  · simp [offspring]
  have hsum := (hasSum_geometric_of_lt_one (r := z / 2) (by linarith [hz.1])
    (by linarith)).mul_right (1 / 2 : ℝ)
  rw [pgf_def, integral_geometricMeasure hp]
  calc ∑' k : ℕ, (((1 - (p : ℝ)) ^ k * (p : ℝ)) • z ^ id k) =
        ∑' k : ℕ, (z / 2) ^ k * (1 / 2) := by
          apply tsum_congr
          intro k
          norm_num [p, div_eq_mul_inv, mul_pow, mul_assoc, mul_left_comm, mul_comm]
       _ = _ := by
          rw [hsum.tsum_eq]
          simp only [offspring, hz'.ne, false_and, ↓reduceIte, Real.rpow_neg_one,
            inv_neg, inv_one, one_mul]
          have h₁ : 0 < 1 - z := sub_pos.mpr hz'
          have h₃ : 0 < 2 - z := by linarith
          have hd : (1-z)⁻¹ + 1 = (2-z)/(1-z) := by field_simp; ring
          rw [hd, show 1 - z / 2 = (2 - z) / 2 by ring, inv_div, inv_div]
          field_simp [h₃.ne']
          ring
