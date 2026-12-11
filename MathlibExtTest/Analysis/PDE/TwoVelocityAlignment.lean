/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.TwoVelocityAlignment
import Mathlib.Tactic.NormNum

/-! # Tests for the two-velocity alignment operator and its characteristics -/

@[expose] public section

open TwoVelocityAlignment

local notation "𝕋" => AddCircle (1 : ℝ)

example : collision 2 2 1 = 2 / 5 ∧ collision 2 1 2 = -(2 / 5) := by
  norm_num [collision, Real.rpow_two]

example : collision 2 0 0 = 0 ∧ collision 2 3 0 = 0 ∧ collision 2 3 3 = 0 := by
  norm_num [collision, Real.rpow_two]

example : collision 1 3 1 = 0 := collision_one _ _

example : 0 < collision (1 / 2) 1 2 :=
  (collision_pos_iff_of_lt_one (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

example {ρ : ℝ} (hρ : 0 < ρ) :
    deriv (fun ε : ℝ => collision 2 (ε * 3) (ρ - ε * 3)) 0 ≠ 0 := by
  exact fun h => (by norm_num : (3 : ℝ) ≠ 0) ((aligned_first_order_iff (by norm_num) hρ 3).1 h)

example : deriv (fun ε : ℝ => collision (1 / 2) (2 + ε * 2) (2 - ε * 2)) 0 = -2 / 2 := by
  apply (isotropic_flux_iff (m := 2) (γ := 1 / 2) (by norm_num) (by norm_num) (-2) 2).2
  norm_num

example (F : Bool → C(𝕋, ℝ)) (t : ℝ) (x : 𝕋) :
    transportedMass F false t x = F false (x + (t : 𝕋)) + F true (x + (t : 𝕋)) := by
  simp [transportedMass, velocity, AddCircle.coe_neg]

example {F : Bool → C(𝕋, ℝ)} (hF : F true = 0) :
    IsInitialLayer 2 F false (fun _ => 0) := by
  refine ⟨continuousOn_const, hF.symm, fun τ _ x => ?_⟩
  simpa [collision, Real.rpow_two] using
    (hasDerivWithinAt_const τ (Set.Ici (0 : ℝ)) (0 : ℝ))

example (F : Bool → C(𝕋, ℝ)) (f : Bool → ℝ → C(𝕋, ℝ)) : ¬ IsMildSolution 2 0 1 F f :=
  fun h => (lt_irrefl (0 : ℝ)) h.1
