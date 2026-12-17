/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PhyslibExt.QuantumMechanics.SymmetricTwoStateDecay

/-!
# Checks for the symmetric two-state decay theorem

## i. Overview

The zero-rate example checks the initial state and complete transfer at `π / 2`.
The unequal-rate example checks real attenuation with no phase difference at a negative time.
-/

open Matrix Complex
open WantedExt.Physics

/-- The two amplitudes for unit coupling and no decay. -/
private noncomputable def oscillating (t : ℝ) : Fin 2 → ℂ :=
  ![(Real.cos t : ℂ), -I * (Real.sin t : ℂ)]

private lemma oscillating_ode (t : ℝ) : HasDerivAt oscillating
    (-(I / (1 : ℂ)) • (!![0, 1; 1, 0] *ᵥ oscillating t)) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [oscillating, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← mul_assoc, I_mul_I]
      using (Real.hasDerivAt_cos t).ofReal_comp
  · simpa [oscillating, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      using ((Real.hasDerivAt_sin t).ofReal_comp.const_mul (-I))

private lemma oscillating_sq (t : ℝ) :
    ‖oscillating t 0‖ ^ 2 = 1 / 4 * (2 + 2 * Real.cos (2 * t)) ∧
    ‖oscillating t 1‖ ^ 2 = 1 / 4 * (2 - 2 * Real.cos (2 * t)) := by
  have h := symmetricTwoState_decay_amplitudes (hbar := 1) (M := 0) (Δ := 1)
    (Ep := 1) (Em := -1) (Gp := 0) (Gm := 0) (by norm_num)
    (by norm_num) (by norm_num) oscillating (by simpa only [ofReal_one] using oscillating_ode)
    (by simp [oscillating]) t
  norm_num at h
  exact h

example : ‖oscillating 0 0‖ ^ 2 = 1 ∧ ‖oscillating 0 1‖ ^ 2 = 0 := by
  norm_num [(oscillating_sq 0).1, (oscillating_sq 0).2]

example : ‖oscillating (Real.pi / 2) 0‖ ^ 2 = 0 ∧
    ‖oscillating (Real.pi / 2) 1‖ ^ 2 = 1 := by
  have hangle : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [(oscillating_sq _).1, (oscillating_sq _).2, hangle, Real.cos_pi]
  norm_num

/-- One constant mode and one attenuating mode, combined in the coordinate basis. -/
private noncomputable def attenuating (t : ℝ) : Fin 2 → ℂ :=
  ![(↑((1 + Real.exp (-t)) / 2) : ℂ), (↑((1 - Real.exp (-t)) / 2) : ℂ)]

private lemma attenuating_ode (t : ℝ) : HasDerivAt attenuating
    (-(I / (1 : ℂ)) • (!![-I / 2, I / 2; I / 2, -I / 2] *ᵥ attenuating t)) t := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · have hd := (((hasDerivAt_const t (1 : ℝ)).add he).div_const 2).ofReal_comp
    convert hd using 1
    · rfl
    · apply Complex.ext <;>
        simp [attenuating, div_eq_mul_inv, Complex.mul_re, Complex.mul_im] <;> ring
  · have hd := (((hasDerivAt_const t (1 : ℝ)).sub he).div_const 2).ofReal_comp
    convert hd using 1
    · rfl
    · apply Complex.ext <;>
        simp [attenuating, div_eq_mul_inv, Complex.mul_re, Complex.mul_im] <;> ring

example : ‖attenuating (-1) 0‖ ^ 2 = ((1 + Real.exp 1) / 2) ^ 2 ∧
    ‖attenuating (-1) 1‖ ^ 2 = ((1 - Real.exp 1) / 2) ^ 2 := by
  have h := symmetricTwoState_decay_amplitudes (hbar := 1) (M := -I / 2) (Δ := I / 2)
    (Ep := 0) (Em := 0) (Gp := 0) (Gm := 2) (by norm_num)
    (by norm_num; ring) (by norm_num; ring) attenuating
    (by simpa only [ofReal_one] using attenuating_ode) (by simp [attenuating]) (-1)
  norm_num at h
  have htwo : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rcases h with ⟨h₀, h₁⟩
  rw [htwo] at h₀ h₁
  rw [h₀, h₁]
  constructor <;> ring
