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

open Biology.LayeredAge Real MeasureTheory Set

namespace Biology.LayeredAgeTest

private def hazard : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun _ => 1, fun _ => 2]
private def stay : Fin 3 → ℝ := ![3 / 4, 1 / 4, 1]
private def rate : Fin 3 → ℝ := ![1 / 2, -1 / 2, 2]

private theorem roots (j : Fin 3) : 2 * stay j * layerTransform (hazard j) (rate j) = 1 := by
  fin_cases j
  · convert eulerLotka_const (d := 1) (p := 3 / 4) (by norm_num) (by norm_num) using 1 <;>
      norm_num [stay, hazard, rate]
  · convert eulerLotka_const (d := 1) (p := 1 / 4) (by norm_num) (by norm_num) using 1 <;>
      norm_num [stay, hazard, rate]
  · convert eulerLotka_const (d := 2) (p := 1) (by norm_num) (by norm_num) using 1 <;>
      norm_num [stay, hazard, rate]

example : IsGreatest {r | ∃ v ≠ 0, (newbornMatrix hazard stay r).mulVec v = 0} (2 : ℝ) := by
  apply leading_isGreatest (l := rate) (2 : Fin 3) _ _ roots
  · intro j a _
    fin_cases j <;> norm_num [hazard]
  · intro j
    fin_cases j <;> norm_num [stay]
  · intro j
    fin_cases j <;> norm_num [rate]

-- A boundary vector at the leading frequency has no upstream age profile at any age.
example {v : Fin 3 → ℝ} (hv : (newbornMatrix hazard stay 2).mulVec v = 0)
    {j : Fin 3} (hj : j < 2) (a : ℝ) : ageProfile (hazard j) 2 (v j) a = 0 := by
  apply ageProfile_eq_zero_before_leading (l := rate) (2 : Fin 3) _ _ roots _ hv hj a
  · intro i x _
    fin_cases i <;> norm_num [hazard]
  · intro i
    fin_cases i <;> norm_num [stay]
  · intro i hi
    fin_cases i <;> norm_num [rate] at *

private noncomputable def firstMass (t : ℝ) := exp ((1 / 2) * t)
private noncomputable def secondMass (t : ℝ) := (exp ((1 / 2) * t) - exp ((-1 / 2) * t)) / 2

-- The integrated equations (8) with initial layer masses (1,0) in the upstream subsystem.
example : firstMass 0 = 1 ∧ secondMass 0 = 0 ∧ ∀ t,
    HasDerivAt firstMass ((1 / 2) * firstMass t) t ∧
    HasDerivAt secondMass ((1 / 2) * firstMass t - (1 / 2) * secondMass t) t := by
  refine ⟨by simp [firstMass], by simp [secondMass], fun t => ?_⟩
  have h₁ := (hasDerivAt_const_mul (1 / 2 : ℝ) (x := t)).exp
  have h₂ := (hasDerivAt_const_mul (-1 / 2 : ℝ) (x := t)).exp
  constructor
  · convert h₁ using 1 <;> simp only [firstMass] <;> ring
  · convert ((h₁.sub h₂).div_const 2) using 1 <;> simp only [firstMass, secondMass] <;> ring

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
    rw [← mul_assoc, ← exp_add]
    rw [mul_div_assoc', mul_sub, ← exp_add, ← exp_add]
    ring_nf
    simp
  have h := hab t (by linarith)
  rw [hf] at h
  have hquad := pow_div_factorial_le_exp (x := t) (by linarith) 2
  norm_num at hquad
  nlinarith [mul_le_mul_of_nonneg_right hB (by linarith : 0 ≤ t),
    mul_nonneg (by linarith : 0 ≤ t - 8) (by linarith : 0 ≤ t)]

end Biology.LayeredAgeTest
