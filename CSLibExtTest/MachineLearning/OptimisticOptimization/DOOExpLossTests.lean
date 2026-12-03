/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OptimisticOptimization.DOOExpLoss
import CSLibExtTest.MachineLearning.OptimisticOptimization.NearOptimalCellsTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the loss of DOO for exponentially decreasing diameters

On the one-point space with `K = 1` (the fixtures of the tests of the number of near-optimal
cells), with `δ(h) = c γ^h` for `c = 1` and `γ = 1/2`: `d = 0` and `C = 1` satisfy the
near-optimality condition up to `δ(0) = 1`, and so do `d = 1` and `C = 1`. The two cases of the
theorem then give, for every `f`, every run with budget `n` a loss at most `(1/2)^{n - 1}`, and
every run with budget `n ≥ 1` a loss at most `2 / n`; with `n = 4`, at most `1/8` and `1/2`.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.DOOExpLossTests

open Finset Cslib.MachineLearning.OptimisticOptimization
open CSLibExtTest.MachineLearning.OptimisticOptimization.NearOptimalCellsTests

/-- `δ(h) = 1 * (1/2)^h`. -/
noncomputable def δ (h : ℕ) : ℝ := 1 * (1 / 2) ^ h

theorem δ_pos (h : ℕ) : 0 < δ h := by
  unfold δ
  positivity

/-- `δ(h) = (1/2)^h` bounds the diameters of the cells of `unitPartition`: it is positive and
nonincreasing, and the semi-metric vanishes on `Unit`, a point. -/
theorem δ_boundsDiameters : unitPartition.BoundsDiameters unitMetric δ := by
  refine ⟨δ_pos, fun h ↦ ?_, fun h i x _ ↦ ?_⟩
  · unfold δ
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ h)) zero_le_one
  · rw [Subsingleton.elim x (unitPartition.center h i), SemiMetric.apply_self]
    exact (δ_pos h).le

/-- Every `f` on `Unit` is locally smooth around a maximizer, for `unitMetric`. -/
theorem isLocallySmoothAroundMax (f : Unit → ℝ) : IsLocallySmoothAroundMax unitMetric f :=
  ⟨(), fun x ↦ by rw [Subsingleton.elim x ()]; simp⟩

/-- On `Unit`, `d = 1` and `C = 1` satisfy the `1`-near-optimality condition up to `1` for every
`f`: a finite set of points of `Unit` has at most one element, and `ε^{-1} ≥ 1` for
`0 < ε ≤ 1`. -/
theorem unit_nearOptimalityCondition_one (f : Unit → ℝ) :
    NearOptimalityCondition unitMetric f 1 1 1 1 := by
  intro ε hε hε1 S _ _
  have hS : (S.card : ℝ) ≤ 1 := by exact_mod_cast S.card_le_univ
  have hinv : (1 : ℝ) ≤ ε ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one]
    exact (one_le_inv₀ hε).2 hε1
  linarith

theorem δ_zero : δ 0 = 1 := by
  simp [δ]

/-- The case `d = 0`: with `C = 1`, every run with budget `n` has loss at most
`1 * (1/2)^{n/1 - 1}`, for every `f`. -/
example (f : Unit → ℝ) {n : ℕ} {e : ℕ → Node 1} {r : Node 1}
    (hrun : unitPartition.IsDOORun f δ n e r) :
    loss f (unitPartition.center r.1 r.2) ≤ 1 * Real.rpow (1 / 2) ((n : ℝ) / 1 - 1) :=
  (hrun.loss_le_of_eq_mul_pow (isLocallySmoothAroundMax f) δ_boundsDiameters
    (unit_wellShaped δ 1) ((unit_nearOptimalityCondition f).mono δ_zero.le) le_rfl one_pos
    one_pos (by norm_num) (by norm_num) (fun _ ↦ rfl)).2 rfl

/-- The case `d = 1`: with `C = 1`, every run with budget `n ≥ 1` has loss at most
`(1 / (1 - (1/2)^1))^{1/1} * n^{-1/1}`, that is `2 / n`, for every `f`. -/
example (f : Unit → ℝ) {n : ℕ} (hn : 1 ≤ n) {e : ℕ → Node 1} {r : Node 1}
    (hrun : unitPartition.IsDOORun f δ n e r) :
    loss f (unitPartition.center r.1 r.2) ≤ 2 / n := by
  have := (hrun.loss_le_of_eq_mul_pow (isLocallySmoothAroundMax f) δ_boundsDiameters
    (unit_wellShaped δ 1) ((unit_nearOptimalityCondition_one f).mono δ_zero.le) zero_le_one
    one_pos one_pos (by norm_num) (by norm_num) (fun _ ↦ rfl)).1 one_pos hn
  simp only [Real.rpow_eq_pow, Real.rpow_one, div_one] at this
  rw [show (-1 : ℝ) = -(1 : ℝ) from rfl, Real.rpow_neg_one] at this
  norm_num at this
  rwa [div_eq_mul_inv]

/-- With `n = 4`, the two cases give the bounds `(1/2)^3 = 1/8` and `2/4 = 1/2`; the first one,
for `d = 0`, is the smaller here. -/
example : Real.rpow (1 / 2) (((4 : ℕ) : ℝ) / 1 - 1) = 1 / 8 := by
  rw [Real.rpow_eq_pow, show (((4 : ℕ) : ℝ) / 1 - 1) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  norm_num

/-- For every `f` and every budget `n`, a run of DOO exists, so the bounds are not vacuous. -/
example (f : Unit → ℝ) (n : ℕ) : ∃ e r, unitPartition.IsDOORun f δ n e r :=
  HierarchicalPartition.exists_isDOORun unitPartition f δ n

end CSLibExtTest.MachineLearning.OptimisticOptimization.DOOExpLossTests
