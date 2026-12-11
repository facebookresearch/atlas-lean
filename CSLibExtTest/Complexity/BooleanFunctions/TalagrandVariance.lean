/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.TalagrandVariance

/-!
# Tests for Talagrand's variance inequality on the Boolean cube

* The dictator `x ↦ x₀` on `{-1, 1}¹` has discrete derivative `1` in coordinate `0`, which agrees
  in absolute value with its coordinate Laplacian.
* A coordinate that the function ignores has zero discrete derivative, and its summand in the
  inequality is `0`.
* The inequality specializes to a fixed dimension, and the single-function bound applies to any
  function.
-/

@[expose] public section

namespace CSLibExtTest.TalagrandVariance

open BooleanCube StatMech.Probability Cslib.TalagrandVarianceWanted Cslib.TalagrandVariance

/-- The dictator `x ↦ x₀` on `{-1, 1}¹`. -/
noncomputable def dictator : BoolCube 1 → ℝ := fun x => cubeVal (x 0)

example (x : BoolCube 1) : discreteDeriv dictator 0 x = 1 := by
  norm_num [discreteDeriv, dictator, cubeVal]

example (x : BoolCube 1) :
    |discreteDeriv dictator 0 x| = |(dictator x - dictator (flipCoord x 0)) / 2| :=
  abs_discreteDeriv dictator 0 x

/-- The dictator `x ↦ x₀` on `{-1, 1}²`, which ignores coordinate `1`. -/
noncomputable def dictator₂ : BoolCube 2 → ℝ := fun x => cubeVal (x 0)

/-- `dictator₂` ignores coordinate `1`, so its discrete derivative there is `0`. -/
theorem discreteDeriv_dictator₂_one : discreteDeriv dictator₂ 1 = fun _ => 0 := by
  funext x
  simp [discreteDeriv, dictator₂]

example :
    bnt_qnorm 2 (discreteDeriv dictator₂ 1) ^ 2 /
        (1 + Real.log (bnt_qnorm 2 (discreteDeriv dictator₂ 1) /
          bnt_qnorm 1 (discreteDeriv dictator₂ 1))) = 0 := by
  simp [discreteDeriv_dictator₂_one, bnt_qnorm, bnt_qnormPow, bnt_uexp]

/-- The inequality in dimension `3`. -/
example : ∃ C : ℝ, 0 < C ∧ ∀ f : BoolCube 3 → ℝ,
    boolVariance f ≤ C * ∑ i,
      (bnt_qnorm 2 (discreteDeriv f i)) ^ 2 /
        (1 + Real.log ((bnt_qnorm 2 (discreteDeriv f i)) /
          (bnt_qnorm 1 (discreteDeriv f i)))) := by
  obtain ⟨C, hC, h⟩ := talagrand_variance_inequality
  exact ⟨C, hC, h 3⟩

example (g : BoolCube 2 → ℝ) :
    ∑ S with S.Nonempty, boolFourierCoeff 2 g S ^ 2 / (S.card : ℝ) ≤
      5 * (bnt_qnorm 2 g ^ 2 / (1 + Real.log (bnt_qnorm 2 g / bnt_qnorm 1 g))) :=
  sum_sq_div_card_le g

end CSLibExtTest.TalagrandVariance
