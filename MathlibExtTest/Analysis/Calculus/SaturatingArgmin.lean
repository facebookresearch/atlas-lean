/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.SaturatingArgmin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tests for the minimizers of a linear term plus a saturating term

The three regimes on concrete values, including the thresholds, positive and negative examples of
minimizers and local minimizers, the derivatives, strict convexity, the projection formula and
the turning-point lemmas.
-/

open Set Real

@[expose] public section

namespace MathlibExtTest.Analysis.Calculus.SaturatingArgmin

/-- `√(9 / 4) = 3 / 2`. -/
theorem sqrt_nine_quarters : √(9 / 4 : ℝ) = 3 / 2 := by
  rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Regime `b ≥ -a`: for `a = 1`, `b = 0`, `M = 1` the minimizer is `0`. -/
example : saturatingArgmin 1 0 1 = 0 := saturatingArgmin_of_neg_le (by norm_num)

/-- The lower threshold `b = -a` belongs to the regime of `0`. -/
example : saturatingArgmin 1 (-1) 1 = 0 := saturatingArgmin_of_neg_le le_rfl

/-- Regime `b ≤ -a (1 + M)²`: for `a = 1`, `b = -5`, `M = 1` the minimizer is `M = 1`. -/
example : saturatingArgmin 1 (-5) 1 = 1 :=
  saturatingArgmin_of_le one_pos zero_le_one (by norm_num)

/-- The upper threshold `b = -a (1 + M)² = -4` belongs to the regime of `M`. -/
example : saturatingArgmin 1 (-4) 1 = 1 :=
  saturatingArgmin_of_le one_pos zero_le_one (by norm_num)

/-- Interior regime: for `a = 1`, `b = -9/4`, `M = 1` the minimizer is `-1 + √(9/4) = 1/2`. -/
theorem saturatingArgmin_interior_example : saturatingArgmin 1 (-9 / 4) 1 = 1 / 2 := by
  rw [saturatingArgmin_of_lt_of_lt (by norm_num) (by norm_num),
    show -(-9 / 4 : ℝ) / 1 = 9 / 4 by norm_num, sqrt_nine_quarters]
  norm_num

/-- For `M = 0` both thresholds equal `-a`, and the minimizer is `0 = M`. -/
example : saturatingArgmin 1 (-1) 0 = 0 := saturatingArgmin_of_le one_pos le_rfl (by norm_num)

/-- `1/2` minimizes `u ↦ u - (9/4) u / (1 + u)` on `[0, 1]`. -/
example : IsMinOn (fun u : ℝ ↦ 1 * u + -9 / 4 * (u / (1 + u))) (Icc 0 1) (1 / 2) :=
  (isMinOn_saturating_iff one_pos zero_le_one (by norm_num)).2
    saturatingArgmin_interior_example.symm

/-- The bound `1` does not minimize `u ↦ u - (9/4) u / (1 + u)` on `[0, 1]` (negative example). -/
example : ¬ IsMinOn (fun u : ℝ ↦ 1 * u + -9 / 4 * (u / (1 + u))) (Icc 0 1) 1 := by
  rw [isMinOn_saturating_iff one_pos zero_le_one (by norm_num), saturatingArgmin_interior_example]
  norm_num

/-- Nor is `0` a local minimizer there (negative example). -/
example : ¬ IsLocalMinOn (fun u : ℝ ↦ 1 * u + -9 / 4 * (u / (1 + u))) (Icc 0 1) 0 := by
  rw [isLocalMinOn_saturating_iff one_pos zero_le_one (by norm_num),
    saturatingArgmin_interior_example]
  norm_num

/-- The minimum value, computed directly: `f(1/2) = -1/4 < 0 = f(0)` and `f(1) = -1/8`. -/
example : (1 : ℝ) * (1 / 2) + -9 / 4 * ((1 / 2) / (1 + 1 / 2)) = -1 / 4 ∧
    (1 : ℝ) * 1 + -9 / 4 * (1 / (1 + 1)) = -1 / 8 := by
  norm_num

/-- First derivative: `f'(1) = 2 + 3 / 4` for `f(u) = 2 u + 3 u / (1 + u)`. -/
example : deriv (fun u : ℝ ↦ 2 * u + 3 * (u / (1 + u))) 1 = 2 + 3 / 4 := by
  rw [deriv_saturating 2 3 (by norm_num)]
  norm_num

/-- Second derivative: `f''(1) = -3 / 4` for `f(u) = 2 u + 3 u / (1 + u)`. -/
example : deriv (deriv fun u : ℝ ↦ 2 * u + 3 * (u / (1 + u))) 1 = -3 / 4 := by
  rw [deriv_deriv_saturating 2 3 (by norm_num)]
  norm_num

/-- The interior regime: stationarity and positivity of the second derivative at `1/2`. -/
example : deriv (fun u : ℝ ↦ 1 * u + -9 / 4 * (u / (1 + u))) (1 / 2) = 0 ∧
    0 < deriv (deriv fun u : ℝ ↦ 1 * u + -9 / 4 * (u / (1 + u))) (1 / 2) := by
  obtain ⟨-, -, h₁, h₂⟩ := saturatingArgmin_interior (a := 1) (b := -9 / 4) (M := 1) one_pos
    zero_le_one (by norm_num) (by norm_num)
  rw [saturatingArgmin_interior_example] at h₁
  exact ⟨h₁, h₂ _ (by norm_num)⟩

/-- Strictly convex on `[0, 1]` for `b = -1`. -/
example : StrictConvexOn ℝ (Icc 0 1) (fun u : ℝ ↦ 3 * u + -1 * (u / (1 + u))) :=
  (strictConvexOn_saturating_iff one_pos).2 (by norm_num)

/-- Not strictly convex on `[0, 1]` for `b = 0` (a linear function; negative example). -/
example : ¬ StrictConvexOn ℝ (Icc 0 1) (fun u : ℝ ↦ 3 * u + 0 * (u / (1 + u))) := by
  rw [strictConvexOn_saturating_iff one_pos]
  norm_num

/-- Not strictly convex on `[0, 1]` for `b = 1` (negative example). -/
example : ¬ StrictConvexOn ℝ (Icc 0 1) (fun u : ℝ ↦ 3 * u + 1 * (u / (1 + u))) := by
  rw [strictConvexOn_saturating_iff one_pos]
  norm_num

/-- The projection formula in the interior regime. -/
example : saturatingArgmin 1 (-9 / 4) 1 = min 1 (max 0 (-1 + √(-(-9 / 4) / 1))) :=
  saturatingArgmin_eq_min_max one_pos zero_le_one

/-- The projection formula for `b > 0`, where `√(-b / a) = 0`: the minimizer is `0`. -/
example : saturatingArgmin 1 2 1 = 0 := by
  rw [saturatingArgmin_eq_min_max one_pos zero_le_one, Real.sqrt_eq_zero'.2 (by norm_num)]
  norm_num

/-- Continuity in `b`. -/
example : Continuous fun b : ℝ ↦ saturatingArgmin 2 b 3 :=
  continuous_saturatingArgmin two_pos (by norm_num)

/-- `x ↦ x²` decreases on `[-1, 0]` and increases on `[0, 2]`, so `0` is its only minimizer and
its only local minimizer on `[-1, 2]`. -/
example (x : ℝ) (hx : x ∈ Icc (-1) 2) :
    (IsMinOn (fun x : ℝ ↦ x ^ 2) (Icc (-1) 2) x ↔ x = 0) ∧
      (IsLocalMinOn (fun x : ℝ ↦ x ^ 2) (Icc (-1) 2) x ↔ x = 0) := by
  have h₀ : StrictAntiOn (fun x : ℝ ↦ x ^ 2) (Icc (-1) 0) := by
    intro a ha b hb hab
    simp only
    nlinarith [ha.2, hb.2]
  have h₁ : StrictMonoOn (fun x : ℝ ↦ x ^ 2) (Icc 0 2) := by
    intro a ha b hb hab
    simp only
    nlinarith [ha.1, hb.1]
  exact ⟨isMinOn_Icc_iff_of_strictAntiOn_of_strictMonoOn (by norm_num) (by norm_num) h₀ h₁ hx,
    isLocalMinOn_Icc_iff_of_strictAntiOn_of_strictMonoOn (by norm_num) (by norm_num) h₀ h₁ hx⟩

/-- Without strict monotonicity the minimizer need not be unique: a constant function is
minimized at every point (negative example). -/
example : IsMinOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc (-1) 2) 1 ∧
    IsMinOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc (-1) 2) 0 :=
  ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩

/-- A linear function with positive slope is minimized on `[0, 2]` only at `0`. -/
example : IsMinOn (fun u : ℝ ↦ 3 * u) (Icc 0 2) 0 ∧ ¬ IsMinOn (fun u : ℝ ↦ 3 * u) (Icc 0 2) 1 := by
  refine ⟨(isMinOn_const_mul_Icc_iff (by norm_num)).2 ⟨fun _ ↦ rfl, by norm_num⟩, ?_⟩
  rw [isMinOn_const_mul_Icc_iff (by norm_num)]
  norm_num

/-- A linear function with negative slope is minimized on `[0, 2]` only at `2`. -/
example : IsMinOn (fun u : ℝ ↦ -3 * u) (Icc 0 2) 2 ∧
    ¬ IsMinOn (fun u : ℝ ↦ -3 * u) (Icc 0 2) 1 := by
  refine ⟨(isMinOn_const_mul_Icc_iff (by norm_num)).2 ⟨by norm_num, fun _ ↦ rfl⟩, ?_⟩
  rw [isMinOn_const_mul_Icc_iff (by norm_num)]
  norm_num

/-- A zero slope makes every point of `[0, 2]` a minimizer. -/
example : IsMinOn (fun u : ℝ ↦ 0 * u) (Icc 0 2) 1 :=
  (isMinOn_const_mul_Icc_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩

end MathlibExtTest.Analysis.Calculus.SaturatingArgmin
