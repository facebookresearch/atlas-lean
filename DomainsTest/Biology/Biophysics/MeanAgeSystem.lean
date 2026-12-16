/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.MeanAgeSystem
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Tests for the mean-age system -/

open MeasureTheory Set Matrix WantedExt.Biology.MeanAgeSystemWanted

-- Unequal pool masses distinguish the donor from the receiver in the age coefficients.
example (t : ℝ) :
    compartmentRhs (fun _ => !![-3, 1; 2, -4]) (fun _ => ![2, 0]) t ![2, 4] ![3, 5] =
      (![0, -12], ![2, -1]) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp only [compartmentRhs, Pi.add_apply, mulVec_apply_eq_sum] <;>
    norm_num [meanAgeMatrix, Fin.sum_univ_two, Finset.univ_fin2]

-- The same matrix loses mass at rates one and three: exit weights use columns, not rows.
example (p : Fin 2 → ℝ → ℝ → ℝ) (a t : ℝ) :
    exitDensity (fun _ => !![-3, 1; 2, -4]) p a t = p 0 a t + 3 * p 1 a t := by
  norm_num [exitDensity, lossRate, Fin.sum_univ_two]

-- A closed two-pool exchange has zero exit flux even for nonzero age densities.
example (p : Fin 2 → ℝ → ℝ → ℝ) (t : ℝ) : transitTime (fun _ => !![-1, 1; 1, -1]) p t = 0 := by
  have hl (j : Fin 2) : lossRate (fun _ => !![-1, 1; 1, -1]) t j = 0 := by
    fin_cases j <;> norm_num [lossRate, Fin.sum_univ_two]
  simp [transitTime, exitDensity, hl]

-- Integration by parts gives weak transport for the stationary exponential density.
private lemma exponential_balance (φ : ℝ → ℝ) (hc : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    φ 0 + (∫ a in Ioi 0, deriv φ a * Real.exp (-a)) - (∫ a in Ioi 0, φ a * Real.exp (-a)) = 0 := by
  let w := fun a : ℝ => Real.exp (-a)
  have hw : ContDiff ℝ 1 w := by dsimp [w]; fun_prop
  have hw' a : HasDerivAt w (-w a) a := by simpa [w] using (hasDerivAt_id a).neg.exp
  have hder a : deriv (fun z => φ z * w z) a = deriv φ a * w a - φ a * w a := by
    exact ((((hc.differentiable one_ne_zero a).hasDerivAt).mul (hw' a)).congr_deriv (by ring)).deriv
  have h := HasCompactSupport.integral_Ioi_deriv_eq (hc.mul hw) hs.mul_right 0
  have h₁ : IntegrableOn (fun a => deriv φ a * w a) (Ioi 0) :=
    (((hc.continuous_deriv le_rfl).mul hw.continuous).integrable_of_hasCompactSupport
      hs.deriv.mul_right).integrableOn
  have h₂ : IntegrableOn (fun a => φ a * w a) (Ioi 0) :=
    ((hc.continuous.mul hw.continuous).integrable_of_hasCompactSupport hs.mul_right).integrableOn
  simp only [hder, integral_sub h₁ h₂] at h
  dsimp [w] at h
  simp only [neg_zero, Real.exp_zero, mul_one] at h
  linarith

-- Apply the full theorem to a nonempty equilibrium: fresh input balances unit loss,
-- so the derivative of a constant mean age forces that age to be one.
example (t : ℝ) (ht : 0 < t) :
    meanAge (d := 1) (fun _ a _ => Real.exp (-a)) (fun _ _ => 1) t 0 = 1 := by
  let p := fun (_ : Fin 1) (a _ : ℝ) => Real.exp (-a)
  let B := fun (_ : ℝ) (_ _ : Fin 1) => (-1 : ℝ)
  let x := fun (_ : ℝ) (_ : Fin 1) => (1 : ℝ)
  have hmass u : HasDerivAt x (B u *ᵥ x u + x u) u := by
    convert! hasDerivAt_const u (x u) using 1
    ext i
    change (∑ j, B u i j * x u j) + x u i = 0
    simp [B, x]
  have hmoment : IntegrableOn (fun a : ℝ => a * Real.exp (-a)) (Ioi 0) := by
    convert Real.GammaIntegral_convergent (s := 2) (by norm_num) using 1
    funext a; norm_num [mul_comm]
  have h := hasDerivAt_meanAge_system 1 0 B x x p (fun _ _ => continuousOn_const)
    ⟨1, by simp [B]⟩ (by simp [B]) (by simp [B])
    (by simp [B]) continuousOn_const ⟨1, by simp [x]⟩ (by simp [x])
    (by simp [x]) (fun u _ => hmass u) (fun _ _ _ _ _ => (Real.exp_pos _).le)
    (by simp [p, x]) (fun _ _ _ => integrableOn_exp_neg_Ioi 0) (fun _ _ _ => hmoment)
    (fun _ _ _ => integral_exp_neg_Ioi_zero) (fun φ hc hs u _ i => ?_) t ht
  · have heq := (h.1 0).unique (hasDerivAt_const t (meanAge p x t 0))
    simp only [Fin.sum_univ_one, sub_self, zero_mul, zero_sub, mul_one, div_one, x] at heq
    change meanAge p x t 0 = 1
    linarith
  · dsimp only [p]
    apply (hasDerivAt_const u (∫ a in Ioi 0, φ a * Real.exp (-a))).congr_deriv
    simpa [x, B, p, Fin.sum_univ_one, sub_eq_add_neg] using (exponential_balance φ hc hs).symm
