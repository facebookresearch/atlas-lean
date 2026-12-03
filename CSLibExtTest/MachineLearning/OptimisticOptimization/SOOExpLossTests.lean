/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OptimisticOptimization.SOOExpLoss
import CSLibExtTest.MachineLearning.OptimisticOptimization.SOODepthTests

/-!
# Tests for the loss of SOO for exponentially decreasing diameters

The fixtures of the tests of the near-optimal cells and of the depth reached by SOO: the partition
of the one-point type with branching factor `K = 1`, its only semi-metric, a constant objective,
and the run of SOO with the constant depth function `H = 1` and budget `2`. The diameter bound is
now `δ(h) = c γ^h` with `c = 1` and `γ = 1/2`, and `d = 1`, `C = 1` satisfy the near-optimality
condition up to `δ 0 = 1`, as a finite set of points has at most one element and `ε^{-1} ≥ 1` for
`0 < ε ≤ 1`. These two facts are new: the existing fixtures have `δ = 1` and `d = 0`, and the
theorem needs `δ(h) = c γ^h` and `d > 0`. The theorem bounds the loss by
`max ((1 / (1 - 1/2))^1 · 2 · (2 / 1)^{-1}) (1 · (1/2)^1) = max 2 (1/2) = 2`. A last test shows
that `0 ^ (-1 / d) = 0` for `d > 0`, the reason the theorem assumes `n ≥ 1`.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.SOOExpLossTests

open Set Finset Cslib.MachineLearning.OptimisticOptimization
open Cslib.MachineLearning.OptimisticOptimization.HierarchicalPartition
open CSLibExtTest.MachineLearning.OptimisticOptimization.NearOptimalCellsTests
open CSLibExtTest.MachineLearning.OptimisticOptimization.SOODepthTests

/-- The diameter bound `δ(h) = 1 · (1/2)^h`. -/
noncomputable def δe : ℕ → ℝ := fun h ↦ 1 * (1 / 2 : ℝ) ^ h

/-- `δe` bounds the diameters of the cells of the one-point partition: it is positive and
nonincreasing, and every distance is `0`. -/
theorem boundsDiameters_δe : unitPartition.BoundsDiameters unitMetric δe := by
  refine ⟨fun h ↦ by unfold δe; positivity, fun h ↦ ?_, fun _ _ x _ ↦ ?_⟩
  · unfold δe
    rw [pow_succ]
    have : (0 : ℝ) ≤ (1 / 2) ^ h := by positivity
    linarith
  · rw [unitMetric_eq_zero]
    unfold δe
    positivity

/-- `d = 1` and `C = 1` satisfy the `1`-near-optimality condition up to `δe 0 = 1`: a finite set of
points of the one-point type has at most one element, and `1 ≤ ε^{-1}` for `0 < ε ≤ 1`. -/
theorem nearOptimality_δe : NearOptimalityCondition unitMetric f 1 (δe 0) 1 1 := by
  intro ε hε hε₀ S _ _
  have hε₁ : ε ≤ 1 := by simpa [δe] using hε₀
  have hcard : (S.card : ℝ) ≤ 1 := by exact_mod_cast S.card_le_univ.trans (by simp)
  have hinv : 1 ≤ ε ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one]
    exact (one_le_inv₀ hε).2 hε₁
  linarith

/-- The theorem on the run with budget `2` and the constant depth function `1`. -/
theorem loss_le :
    loss f (unitPartition.center (Node.root : Node 1).1 (Node.root : Node 1).2) ≤
      max (Real.rpow (1 / (1 - Real.rpow (1 / 2) 1)) (1 / 1) * (1 / 2 : ℝ)⁻¹ *
        Real.rpow (((2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) (-1 / 1)) (1 * (1 / 2 : ℝ) ^ 1) :=
  isSOORun.loss_le_max_of_eq_mul_pow ⟨(), smooth⟩ boundsDiameters_δe (unit_wellShaped δe 1)
    nearOptimality_δe one_pos one_pos one_pos (by norm_num) (by norm_num) (fun _ ↦ rfl) le_rfl
    (by norm_num)

/-- The bound is `2`. -/
example : max (Real.rpow (1 / (1 - Real.rpow (1 / 2) 1)) (1 / 1) * (1 / 2 : ℝ)⁻¹ *
    Real.rpow (((2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) (-1 / 1)) (1 * (1 / 2 : ℝ) ^ 1) = 2 := by
  simp only [Real.rpow_eq_pow, Real.rpow_one, div_one, Nat.cast_ofNat, Nat.cast_one]
  rw [show (-1 : ℝ) = -(1 : ℝ) from rfl, Real.rpow_neg_one]
  norm_num

/-- Why the theorem assumes `n ≥ 1`: for `d > 0`, the real power `0 ^ (-1 / d)` is `0`, so with
`n = 0` the first term of the bound would vanish and the bound would be `c * γ ^ H`. -/
example {d : ℝ} (hd : 0 < d) : Real.rpow 0 (-1 / d) = 0 :=
  Real.zero_rpow (by have : 0 < 1 / d := one_div_pos.2 hd; rw [neg_div]; linarith)

end CSLibExtTest.MachineLearning.OptimisticOptimization.SOOExpLossTests
