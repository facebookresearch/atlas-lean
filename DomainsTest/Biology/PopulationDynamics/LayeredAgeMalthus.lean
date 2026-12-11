/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationDynamics.LayeredAgeMalthus

/-! # A three-layer cascade with a slower upstream transient

Take division rates `(1,1,2)` and staying probabilities `(3/4,1/4,1)`.
The third layer leads. Neither of the first two layers occurs in the leading age profile.
For these constant hazards the isolated adjoint weights may be chosen constant, so the
upstream error norms are proportional to the rescaled layer masses.
-/

@[expose] public section

open Biology.LayeredAge Real MeasureTheory Set Filter
open scoped Topology

namespace Biology.LayeredAgeTest

private def hazard : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun _ => 1, fun _ => 2]
private noncomputable def stay : Fin 3 → ℝ := ![3 / 4, 1 / 4, 1]
private noncomputable def rate : Fin 3 → ℝ := ![1 / 2, -1 / 2, 2]

private theorem roots (j : Fin 3) : 2 * stay j * layerTransform (hazard j) (rate j) = 1 := by
  fin_cases j
  · convert eulerLotka_const (d := 1) (p := 3 / 4) (by norm_num) (by norm_num) using 1
    norm_num [stay, hazard, rate]
  · convert eulerLotka_const (d := 1) (p := 1 / 4) (by norm_num) (by norm_num) using 1
    norm_num [stay, hazard, rate]
  · convert eulerLotka_const (d := 2) (p := 1) (by norm_num) (by norm_num) using 1
    norm_num [stay, hazard, rate]

private theorem hazard_pos (j : Fin 3) (a : ℝ) : 0 < hazard j a := by
  fin_cases j <;> norm_num [hazard]

private theorem stay_pos (j : Fin 3) : 0 < stay j := by
  fin_cases j <;> norm_num [stay]

example : IsGreatest {r | ∃ v ≠ 0, (newbornMatrix hazard stay r).mulVec v = 0} (2 : ℝ) := by
  refine leading_isGreatest (l := rate) (2 : Fin 3) (fun j a _ => hazard_pos j a) stay_pos roots ?_
  intro j
  fin_cases j <;> norm_num [rate]

-- A boundary vector at the leading frequency has no upstream age profile at any age.
example {v : Fin 3 → ℝ} (hv : (newbornMatrix hazard stay 2).mulVec v = 0)
    {j : Fin 3} (hj : j < 2) (a : ℝ) : ageProfile (hazard j) 2 (v j) a = 0 := by
  refine ageProfile_eq_zero_before_leading (l := rate) (2 : Fin 3) (fun i x _ => hazard_pos i x)
    stay_pos roots ?_ hv hj a
  intro i hi
  fin_cases i <;> norm_num [rate] at *

private noncomputable def firstMass (t : ℝ) := exp ((1 / 2) * t)
private noncomputable def secondMass (t : ℝ) := (exp ((1 / 2) * t) - exp ((-1 / 2) * t)) / 2

-- Equation (8), with the actual initial masses (1,0) in the upstream subsystem.
example : firstMass 0 = 1 ∧ secondMass 0 = 0 ∧ ∀ t,
    HasDerivAt firstMass ((1 / 2) * firstMass t) t ∧
    HasDerivAt secondMass ((1 / 2) * firstMass t - (1 / 2) * secondMass t) t := by
  refine ⟨by simp [firstMass], by simp [secondMass], fun t => ?_⟩
  have h₁ := (hasDerivAt_const_mul (1 / 2 : ℝ) (x := t)).exp
  have h₂ := (hasDerivAt_const_mul (-1 / 2 : ℝ) (x := t)).exp
  constructor
  · change HasDerivAt (fun x : ℝ => exp ((1 / 2) * x)) ((1 / 2) * exp ((1 / 2) * t)) t
    rwa [mul_comm (1 / 2 : ℝ) (exp _)]
  · unfold firstMass secondMass
    convert ((h₁.sub h₂).div_const 2) using 1 <;> first | rfl | ring

-- The normalized mass does converge to zero; the issue is its claimed rate, not the limit.
example : Tendsto (fun t => exp (-2 * t) * secondMass t) atTop (𝓝 0) := by
  have h (k : ℝ) (hk : k < 0) : Tendsto (fun t => exp (k * t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg hk).2 tendsto_id)
  have he (t : ℝ) : exp (-2 * t) * secondMass t =
      (exp ((-3 / 2) * t) - exp ((-5 / 2) * t)) / 2 := by
    unfold secondMass
    rw [mul_div_assoc', mul_sub, ← exp_add, ← exp_add]
    ring_nf
  simp_rw [he]
  simpa using ((h (-3 / 2) (by norm_num)).sub (h (-5 / 2) (by norm_num))).div_const 2

-- Equation (5) would bound this quantity by an affine function: initial second mass is zero.
example : ¬ ∃ A B : ℝ, ∀ t ≥ 0,
    exp ((5 / 2) * t) * (exp (-2 * t) * secondMass t) ≤ A + B * t := by
  rintro ⟨A, B, hab⟩
  let t := 8 * (|A| + |B| + 1)
  have ht : 8 ≤ t := by dsimp [t]; linarith [abs_nonneg A, abs_nonneg B]
  have hA : A ≤ t / 8 := by dsimp [t]; linarith [le_abs_self A, abs_nonneg B]
  have hB : B ≤ t / 8 := by dsimp [t]; linarith [le_abs_self B, abs_nonneg A]
  have hf : exp ((5 / 2) * t) * (exp (-2 * t) * secondMass t) = (exp t - 1) / 2 := by
    unfold secondMass
    rw [← mul_assoc, ← exp_add, mul_div_assoc', mul_sub, ← exp_add, ← exp_add]
    ring_nf
    simp [add_comm]
  have h := hab t (by linarith)
  rw [hf] at h
  have hquad := pow_div_factorial_le_exp (x := t) (by linarith) 2
  norm_num at hquad
  nlinarith [mul_le_mul_of_nonneg_right hB (by linarith : 0 ≤ t),
    mul_nonneg (by linarith : 0 ≤ t - 8) (by linarith : 0 ≤ t)]

end Biology.LayeredAgeTest
