/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PACLearning.ReplicableMeanEstimation

/-!
# Tests for replicable mean estimation

Region midpoints with the offset `1/4` and the width `1/2`: a point of a full cell is rounded to
the cell's midpoint, a point below the offset to the midpoint of the first region `[0, 1/4)`, and
the point `1` to the midpoint of the last region `[3/4, 1]`, which contains it. The output of rSTAT
at a fixed offset and sample, the width for concrete parameters and the uniform offset law are
checked by hand, and the coin theorem is applied with explicit parameters.
-/

namespace Cslib.MachineLearning.PACLearning.ReplicableMeanEstimation

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

-- A point of the cell `[1/4, 3/4)` is rounded to its midpoint `1/2`.
example : regionMidpoint (1 / 2) (1 / 4) (3 / 5) = 1 / 2 := by
  have h : ⌊((3 / 5 : ℝ) - 1 / 4) / (1 / 2)⌋ = 0 := by norm_num [Int.floor_eq_iff]
  rw [regionMidpoint, h]
  norm_num

-- A point below the offset lies in the first region `[0, 1/4)`, whose midpoint is `1/8`.
example : regionMidpoint (1 / 2) (1 / 4) (1 / 10) = 1 / 8 := by
  have h : ⌊((1 / 10 : ℝ) - 1 / 4) / (1 / 2)⌋ = -1 := by norm_num [Int.floor_eq_iff]
  rw [regionMidpoint, h]
  norm_num

-- The point `1` lies in the last region `[3/4, 1]`, cut at `1`, whose midpoint is `7/8`.
example : regionMidpoint (1 / 2) (1 / 4) 1 = 7 / 8 := by
  have h : ⌊((1 : ℝ) - 1 / 4) / (1 / 2)⌋ = 1 := by norm_num [Int.floor_eq_iff]
  rw [regionMidpoint, h]
  norm_num

-- With `τ = 1/4`, `ρ = 1/2` and `δ = 1/4` the width is `1/2`. At the offset `1/4`, rSTAT for the
-- identity returns `1/2` on the sample `(0, 1, 1/2)`, whose average `1/2` lies in `[1/4, 3/4)`.
example : (rstat (fun x : ℝ => x) measurable_id (1 / 4) (1 / 2) (1 / 4) 3).outputKernel
    (1 / 4, ![0, 1, 1 / 2]) = Measure.dirac (1 / 2) := by
  have hw : regionWidth (1 / 4) (1 / 2) (1 / 4) = 1 / 2 := by norm_num [regionWidth]
  have hmean : (𝔼 i, (![0, 1, 1 / 2] : Fin 3 → ℝ) i) = 1 / 2 := by
    rw [Finset.expect_eq_sum_div_card]
    simp [Fin.sum_univ_succ]
    norm_num
  have h : ⌊((1 / 2 : ℝ) - 1 / 4) / (1 / 2)⌋ = 0 := by norm_num [Int.floor_eq_iff]
  rw [outputKernel_rstat_apply]
  simp only [hw]
  rw [hmean, regionMidpoint, h]
  norm_num

-- With `τ = 1/10`, `ρ = 1/2` and `δ = 1/10`, the width is `2τ / (ρ + 1 - 2δ) = 2/13`.
example : regionWidth (1 / 10) (1 / 2) (1 / 10) = 2 / 13 := by
  norm_num [regionWidth]

-- The offset law for the width `2` gives `[0, 1]` probability one half.
example : (offsetLaw 2 : Measure ℝ) (Icc 0 1) = 1 / 2 := by
  have hsub : Ico (0 : ℝ) 2 ∩ Icc 0 1 = Icc 0 1 :=
    inter_eq_right.2 (Icc_subset_Ico_right (by norm_num))
  rw [coe_offsetLaw (by norm_num), cond_apply measurableSet_Ico, hsub, Real.volume_Ico,
    Real.volume_Icc, sub_zero, sub_zero, ENNReal.ofReal_one, mul_one, ENNReal.ofReal_ofNat,
    one_div]

-- The coin theorem with `τ = 1/10`, `ρ = 1/2`, `δ = 1/10` and `m = 50000` flips: since
-- `log 20 ≤ 19`, the sample size `2 log 20 / (τ² (ρ - 2δ)²)` is below `50000`.
example :
    (rstat (fun b : Bool => if b then (1 : ℝ) else 0) (measurable_of_finite _) (1 / 10) (1 / 2)
        (1 / 10) 50000).IsReplicable univ (ENNReal.ofReal (1 / 2)) ∧
      (rstat (fun b : Bool => if b then (1 : ℝ) else 0) (measurable_of_finite _) (1 / 10)
        (1 / 2) (1 / 10) 50000).IsEstimator univ
        (fun D : ProbabilityMeasure Bool => (D : Measure Bool).real {true}) (1 / 10)
        (ENNReal.ofReal (1 / 10)) := by
  refine isReplicable_and_isEstimator_rstat_coin (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_
  have hlog : Real.log (2 / (1 / 10)) ≤ 19 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / (1 / 10))
    norm_num at this ⊢
    linarith
  rw [div_le_iff₀ (by norm_num)]
  push_cast
  nlinarith

end Cslib.MachineLearning.PACLearning.ReplicableMeanEstimation
