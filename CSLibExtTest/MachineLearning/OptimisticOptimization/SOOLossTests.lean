/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OptimisticOptimization.SOOLoss
import CSLibExtTest.MachineLearning.OptimisticOptimization.SOODepthTests

/-!
# Tests for the loss of SOO

The fixtures of the tests of the near-optimal cells and of the depth reached by SOO: the partition
of the one-point type with branching factor `K = 1`, all of whose cells are the whole space, with
its only semi-metric, the diameter bound `δ = 1` and a constant objective. The cells are well
shaped with constant `ν = 1`, and `d = 0` and `C = 1` satisfy the near-optimality condition up to
`δ 0`, as a finite set of points has at most one element. For the constant depth function `H = 1`,
the run of SOO with budget `2` of the tests of the depth reached by SOO expands the root, then the
node `(1, 0)`, and `h(2) = 1`, the least `h` with `2 ≤ C H ∑_{l ≤ h} δ(l)^0 = h + 1`; the theorem
bounds the loss by `δ (min 1 2) = 1`. With budget `0` the run returns the root, and `h(0) = 0`.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.SOOLossTests

open Set Finset Cslib.MachineLearning.OptimisticOptimization
open Cslib.MachineLearning.OptimisticOptimization.HierarchicalPartition
open CSLibExtTest.MachineLearning.OptimisticOptimization.NearOptimalCellsTests
open CSLibExtTest.MachineLearning.OptimisticOptimization.SOODepthTests

/-- The constant objective is locally smooth around its maximizer `()`. -/
theorem isLocallySmoothAroundMax : IsLocallySmoothAroundMax unitMetric f := ⟨(), smooth⟩

/-- `d = 0` and `C = 1` satisfy the `1`-near-optimality condition up to `δ 0 = 1`. -/
theorem nearOptimality : NearOptimalityCondition unitMetric f 1 (δ 0) 0 1 :=
  unit_nearOptimalityCondition f

/-- The sum `∑_{l ≤ h} δ(l)^(-0)` is `h + 1`. -/
theorem sum_rpow (h : ℕ) : ∑ l ∈ range (h + 1), Real.rpow (δ l) (-0) = h + 1 := by
  have h₁ : ∀ l, Real.rpow (δ l) (-0) = 1 := fun l ↦ by
    rw [neg_zero, Real.rpow_eq_pow, Real.rpow_zero]
  simp only [h₁, sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- `h(2) = 1`: the least `h` with `2 ≤ 1 * 1 * ∑_{l ≤ h} δ(l)^0 = h + 1`. -/
theorem isLeast_one :
    IsLeast {h : ℕ | ((2 : ℕ) : ℝ) ≤ 1 * ((1 : ℕ) : ℝ) * ∑ l ∈ range (h + 1),
      Real.rpow (δ l) (-0)} 1 := by
  refine ⟨?_, fun h hh ↦ ?_⟩
  · change ((2 : ℕ) : ℝ) ≤ 1 * ((1 : ℕ) : ℝ) * ∑ l ∈ range (1 + 1), Real.rpow (δ l) (-0)
    rw [sum_rpow]
    norm_num
  · change ((2 : ℕ) : ℝ) ≤ 1 * ((1 : ℕ) : ℝ) * ∑ l ∈ range (h + 1), Real.rpow (δ l) (-0) at hh
    rw [sum_rpow] at hh
    have : (1 : ℝ) ≤ h := by push_cast at hh; linarith
    exact_mod_cast this

/-- The theorem on the run with budget `2`: the loss is at most `δ (min (h(2)) 2) = 1`. -/
example : loss f (unitPartition.center (Node.root : Node 1).1 (Node.root : Node 1).2) ≤ 1 := by
  obtain ⟨hn, hleast, hloss⟩ := isSOORun.exists_isLeast_and_loss_le isLocallySmoothAroundMax
    boundsDiameters (unit_wellShaped δ 1) nearOptimality le_rfl one_pos le_rfl
  rw [hleast.unique isLeast_one] at hloss
  exact hloss

/-- With budget `0`, the run makes no sweep and returns the root, and the theorem gives
`h(0) = 0`. -/
example (e' : ℕ → Node 1) : ∃ hn, IsLeast {h : ℕ | ((0 : ℕ) : ℝ) ≤
      1 * ((1 : ℕ) : ℝ) * ∑ l ∈ range (h + 1), Real.rpow (δ l) (-0)} hn ∧ hn = 0 := by
  have hrun : unitPartition.IsSOORun f (fun _ ↦ 1) 0 e' Node.root :=
    ⟨.finish, Set.mem_singleton _, fun m hm ↦ by rw [Set.mem_singleton_iff.1 hm]⟩
  obtain ⟨hn, hleast, -⟩ := hrun.exists_isLeast_and_loss_le isLocallySmoothAroundMax boundsDiameters
    (unit_wellShaped δ 1) nearOptimality le_rfl one_pos le_rfl
  refine ⟨hn, hleast, Nat.le_zero.1 (hleast.2 ?_)⟩
  change ((0 : ℕ) : ℝ) ≤ 1 * ((1 : ℕ) : ℝ) * ∑ l ∈ range (0 + 1), Real.rpow (δ l) (-0)
  rw [sum_rpow]
  norm_num

end CSLibExtTest.MachineLearning.OptimisticOptimization.SOOLossTests
