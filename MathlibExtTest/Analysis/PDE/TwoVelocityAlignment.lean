/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.TwoVelocityAlignment
import Mathlib.Analysis.Calculus.ContDiff.Basic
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
  simp [transportedMass, velocity]

example {F : Bool → C(𝕋, ℝ)} (hF : F true = 0) :
    IsInitialLayer 2 F false (fun _ => 0) := by
  refine ⟨continuousOn_const, hF.symm, fun τ _ x => ?_⟩
  simpa [collision, Real.rpow_two] using
    (hasDerivWithinAt_const τ (Set.Ici (0 : ℝ)) (0 : ℝ))

example (F : Bool → C(𝕋, ℝ)) (f : Bool → ℝ → C(𝕋, ℝ)) : ¬ IsMildSolution 2 0 1 F f :=
  fun h => (lt_irrefl (0 : ℝ)) h.1

-- For either direction and every threshold, the constant pair meets all the data hypotheses,
-- including when the minority bounds coincide or the derivative bound is zero.
example {μ L D c : ℝ} (hμ : 0 < μ) (hL : μ ≤ L) (hD : 0 ≤ D) (hc : 1 < c) (k : Bool) :
    let F := fun j : Bool => ContinuousMap.const 𝕋 (if j = k then c * L + 1 else L)
    (∀ j x, 0 ≤ F j x) ∧
      (∀ j, ContDiff ℝ 2 (fun x : ℝ => F j (x : 𝕋))) ∧
      (∀ x, F (!k) x ∈ Set.Icc μ L) ∧
      (∀ j (x : ℝ), |deriv (fun y : ℝ => F j (y : 𝕋)) x| ≤ D) ∧
      (∀ x y, c * F (!k) y ≤ F k x) := by
  have hpos : 0 < L := hμ.trans_le hL
  have hcpos : 0 < c := zero_lt_one.trans hc
  refine ⟨?_, fun _ => contDiff_const, ?_, ?_, ?_⟩
  · intro j x
    change 0 ≤ (if j = k then c * L + 1 else L)
    split <;> positivity
  · intro x
    simpa using (show L ∈ Set.Icc μ L from ⟨hL, le_rfl⟩)
  · intro j x
    change |deriv (fun _ : ℝ => if j = k then c * L + 1 else L) x| ≤ D
    simpa only [deriv_const, abs_zero] using hD
  · intro x y
    simp
