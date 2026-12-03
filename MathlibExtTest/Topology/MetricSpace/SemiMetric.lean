/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.MetricSpace.SemiMetric
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tests for semi-metrics

The semi-metric `ℓ(x, y) = ‖x - y‖ ^ α` on a normed additive commutative group, for `α > 0`: it
satisfies the triangle inequality for `α = 1`, and fails it on `ℝ` for `α = 2`. The discrete
semi-metric on a type with decidable equality. Balls: their centers, a ball of `|x - y| ^ 2` on
`ℝ`, the empty ball of radius `0` and a nonempty ball of radius `1`.
-/

namespace SemiMetricTests

/-! ## The semi-metric `‖x - y‖ ^ α` -/

/-- The semi-metric `ℓ(x, y) = ‖x - y‖ ^ α` on a normed additive commutative group, for
`α > 0`. -/
noncomputable def normRpow {E : Type*} [NormedAddCommGroup E] {α : ℝ} (hα : 0 < α) :
    SemiMetric E where
  toFun x y := ‖x - y‖ ^ α
  nonneg' _ _ := Real.rpow_nonneg (norm_nonneg _) α
  symm' x y := by rw [norm_sub_rev]
  eq_zero_iff' x y := by rw [Real.rpow_eq_zero (norm_nonneg _) hα.ne', norm_sub_eq_zero_iff]

theorem normRpow_apply {E : Type*} [NormedAddCommGroup E] {α : ℝ} (hα : 0 < α) (x y : E) :
    normRpow hα x y = ‖x - y‖ ^ α := rfl

/-- For `α = 1`, `‖x - y‖ ^ α` is the distance of the norm, which satisfies the triangle
inequality. -/
example {E : Type*} [NormedAddCommGroup E] (x y z : E) :
    normRpow one_pos x z ≤ normRpow one_pos x y + normRpow one_pos y z := by
  simpa [normRpow_apply] using norm_sub_le_norm_sub_add_norm_sub x y z

/-- For `α = 2` on `ℝ`, the triangle inequality fails: `ℓ(0, 2) = 4 > 2 = ℓ(0, 1) + ℓ(1, 2)`. -/
example : ¬ normRpow (E := ℝ) two_pos 0 2 ≤
    normRpow (E := ℝ) two_pos 0 1 + normRpow (E := ℝ) two_pos 1 2 := by
  simp only [normRpow_apply, Real.rpow_two, Real.norm_eq_abs]
  norm_num

/-- The semi-metric `|x - y| ^ 2` on `ℝ` vanishes at `(3, 3)` and is positive at `(3, 4)`. -/
example : normRpow (E := ℝ) two_pos 3 3 = 0 ∧ 0 < normRpow (E := ℝ) two_pos 3 4 :=
  ⟨SemiMetric.apply_self _ 3, SemiMetric.pos_of_ne _ (by norm_num)⟩

/-! ## The discrete semi-metric -/

/-- The discrete semi-metric: `0` on the diagonal and `1` off it. -/
def discrete (X : Type*) [DecidableEq X] : SemiMetric X where
  toFun x y := if x = y then 0 else 1
  nonneg' x y := by split_ifs <;> norm_num
  symm' x y := by simp only [eq_comm]
  eq_zero_iff' x y := by split_ifs <;> simp_all

theorem discrete_apply {X : Type*} [DecidableEq X] (x y : X) :
    discrete X x y = if x = y then 0 else 1 := rfl

/-- The ball of radius `1` of the discrete semi-metric is the singleton of its center. -/
example {X : Type*} [DecidableEq X] (x : X) : (discrete X).ball x 1 = {x} := by
  ext y
  by_cases h : x = y <;> simp [discrete_apply, h, eq_comm]

/-! ## Balls -/

/-- A ball of radius `1 / 2` contains its center. -/
example {X : Type*} (ℓ : SemiMetric X) (x : X) : x ∈ ℓ.ball x (1 / 2) :=
  ℓ.mem_ball_self (by norm_num)

/-- The ball of radius `1` centered at `0` of `|x - y| ^ 2` on `ℝ` holds `1 / 2` but not `1`. -/
example : (1 / 2 : ℝ) ∈ (normRpow (E := ℝ) two_pos).ball 0 1 ∧
    (1 : ℝ) ∉ (normRpow (E := ℝ) two_pos).ball 0 1 := by
  simp only [SemiMetric.mem_ball, normRpow_apply, Real.rpow_two, Real.norm_eq_abs]
  norm_num

/-- A ball of radius `0` is empty, even at its center. -/
example {X : Type*} (ℓ : SemiMetric X) (x : X) : ℓ.ball x 0 = ∅ ∧ x ∉ ℓ.ball x 0 :=
  ⟨ℓ.ball_eq_empty.2 le_rfl, by simp⟩

/-- A ball of radius `1` is not empty. -/
example {X : Type*} (ℓ : SemiMetric X) (x : X) : ℓ.ball x 1 ≠ ∅ :=
  fun h ↦ absurd (ℓ.ball_eq_empty.1 h) (by norm_num)

end SemiMetricTests
