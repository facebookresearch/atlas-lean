/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeNoiseUniformComponent
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (x : BoolCube 4) : IsGreatest {a : ℝ | ∀ y : BoolCube 4,
    a/16 ≤ ∏ i,(1+(1/2:ℝ)*cubeVal (x i)*cubeVal (y i))/2} (1/16:ℝ) := by
  have h := (cube_noise_uniform_component 4 (1/2) (by norm_num)).1 x
  norm_num at h ⊢; exact h

/-! Endpoints: in positive dimension the constant is `0` at `ρ = 1` and `ρ = -1`. -/

example (x : BoolCube 3) : IsGreatest {a : ℝ | ∀ y : BoolCube 3,
    a/8 ≤ ∏ i,(1+(1:ℝ)*cubeVal (x i)*cubeVal (y i))/2} 0 := by
  have h := (cube_noise_uniform_component 3 1 (by norm_num)).1 x
  norm_num at h ⊢; exact h

example (x : BoolCube 3) : IsGreatest {a : ℝ | ∀ y : BoolCube 3,
    a/8 ≤ ∏ i,(1+(-1:ℝ)*cubeVal (x i)*cubeVal (y i))/2} 0 := by
  have h := (cube_noise_uniform_component 3 (-1) (by norm_num)).1 x
  norm_num at h ⊢; exact h

/-! Dimension zero: the cube has one point and the constant is `1`, even at `ρ = -1`. -/

example (x : BoolCube 0) : IsGreatest {a : ℝ | ∀ y : BoolCube 0,
    a/1 ≤ ∏ i,(1+(-1:ℝ)*cubeVal (x i)*cubeVal (y i))/2} 1 := by
  have h := (cube_noise_uniform_component 0 (-1) (by norm_num)).1 x
  norm_num at h ⊢; exact h

/-! A one-bit point mass at `ρ = -1/2`: the noisy values are `1/4` and `3/4`, the constant is
`1/2` and the average is `1/2`. -/

/-- The point mass at the all-true point of the one-bit cube. -/
private noncomputable def pointMassOne : BoolCube 1 → ℝ := fun y => if y 0 then 1 else 0

private theorem sum_boolCube_one (g : BoolCube 1 → ℝ) :
    ∑ y, g y = g (fun _ => true) + g (fun _ => false) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]; rfl

private theorem noise_pointMassOne_true : boolNoiseOp (-1/2) pointMassOne (fun _ => true) = 1/4 := by
  rw [boolNoiseOp, sum_boolCube_one]; norm_num [pointMassOne, cubeVal]

private theorem noise_pointMassOne_false : boolNoiseOp (-1/2) pointMassOne (fun _ => false) = 3/4 := by
  rw [boolNoiseOp, sum_boolCube_one]; norm_num [pointMassOne, cubeVal]

private theorem expect_pointMassOne : (𝔼 y, pointMassOne y) = 1/2 := by
  rw [expect_eq_sum_div_two_pow, sum_boolCube_one]; norm_num [pointMassOne]

private theorem pointMassOne_nonneg (y : BoolCube 1) : 0 ≤ pointMassOne y := by
  unfold pointMassOne; split <;> norm_num

/-- The floor `c` times the average is attained at the all-true point. -/
example : (1/2:ℝ) * (𝔼 y, pointMassOne y) ≤ boolNoiseOp (-1/2) pointMassOne (fun _ => true) ∧
    (1/2:ℝ) * (𝔼 y, pointMassOne y) = 1/4 := by
  have h := (cube_noise_uniform_component 1 (-1/2) (by norm_num [abs_div])).2.1 pointMassOne
    pointMassOne_nonneg (fun _ => true)
  norm_num [abs_div] at h
  exact ⟨by norm_num [h], by rw [expect_pointMassOne]; norm_num⟩

/-- Strict positivity at both points. -/
example : ∀ x, 0 < boolNoiseOp (-1/2) pointMassOne x :=
  (cube_noise_uniform_component 1 (-1/2) (by norm_num [abs_div])).2.2.1
    (by norm_num [abs_div]) pointMassOne pointMassOne_nonneg ⟨fun _ => true, by simp [pointMassOne]⟩

/-- The oscillation bound `(1 - c) (u - l) = 1/2` is attained. -/
example : |boolNoiseOp (-1/2) pointMassOne (fun _ => true) -
      boolNoiseOp (-1/2) pointMassOne (fun _ => false)| ≤ (1 - 1/2) * (1 - 0) ∧
    |boolNoiseOp (-1/2) pointMassOne (fun _ => true) -
      boolNoiseOp (-1/2) pointMassOne (fun _ => false)| = (1 - 1/2) * (1 - 0) := by
  have h := (cube_noise_uniform_component 1 (-1/2) (by norm_num [abs_div])).2.2.2 pointMassOne 0 1
    (fun y => ⟨pointMassOne_nonneg y, by unfold pointMassOne; split <;> norm_num⟩)
    (fun _ => true) (fun _ => false)
  norm_num [abs_div] at h
  refine ⟨by norm_num; exact h, ?_⟩
  rw [noise_pointMassOne_true, noise_pointMassOne_false]; norm_num [abs_div]
