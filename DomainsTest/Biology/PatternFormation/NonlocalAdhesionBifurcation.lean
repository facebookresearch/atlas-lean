/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PatternFormation.NonlocalAdhesionBifurcation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Tests of the adhesion mode and its critical strength -/

@[expose] public section

noncomputable section

open NonlocalAdhesion Real

-- The zero mode is conserved even at nonzero adhesion strength.
example (h ω : ℝ → ℝ) (b α x : ℝ) : linearEvolution h ω α b (fun _ => 1) x = 0 := by
  simpa using (mode_dispersion h ω b α 0 x).1

-- With no linear response a nonzero mode is purely diffusive.
example (ω : ℝ → ℝ) (b α c q x : ℝ) :
    linearEvolution (fun _ => c) ω α b (fun y => sin (q * y)) x = -q ^ 2 * sin (q * x) := by
  rw [(mode_dispersion _ _ _ _ _ _).2]
  simp only [deriv_const, mul_zero, zero_mul, zero_sub]
  ring

private theorem uniform_moment (q : ℝ) (hq : q ≠ 0) :
    sineMoment (fun _ => 1 / 2) q = (1 - cos q) / (2 * q) := by
  rw [sineMoment, intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_mul_left sin hq]
  simp [smul_eq_mul]
  ring

-- Exact crossing of two even modes, not a floating-point test. Their angular wavenumbers
-- are 2q and 3q for q = arccos(-7/8), and the fundamental period is strictly greater than two.
example : ∃ L : ℝ, 2 < L ∧ 0 < sineMoment (fun _ => 1 / 2) (2 * π * 2 / L) ∧
    0 < sineMoment (fun _ => 1 / 2) (2 * π * 3 / L) ∧
    criticalStrength id (fun _ => 1 / 2) L 1 2 = criticalStrength id (fun _ => 1 / 2) L 1 3 := by
  let q : ℝ := arccos (-7 / 8)
  have hq : 0 < q := arccos_pos.mpr (by norm_num)
  have hπ : q < π := arccos_lt_pi.mpr (by norm_num)
  have hc : cos q = -7 / 8 := cos_arccos (by norm_num) (by norm_num)
  let L := 2 * π / q
  have hf (i : ℝ) : 2 * π * i / L = i * q := by dsimp [L]; field_simp [pi_ne_zero, hq.ne']
  have h₂ : sineMoment (fun _ => 1 / 2) (2 * q) = (15 / 32) / (2 * (2 * q)) := by
    rw [uniform_moment _ (by positivity), cos_two_mul, hc]; norm_num
  have h₃ : sineMoment (fun _ => 1 / 2) (3 * q) = (135 / 128) / (2 * (3 * q)) := by
    rw [uniform_moment _ (by positivity), cos_three_mul, hc]; norm_num
  refine ⟨L, (lt_div_iff₀ hq).mpr (by linarith), ?_, ?_, ?_⟩
  · rw [hf, h₂]; positivity
  · rw [hf, h₃]; positivity
  · simp only [criticalStrength, Nat.cast_ofNat, hf, h₂, h₃, deriv_id, one_mul]
    dsimp [L]
    field_simp [pi_ne_zero, hq.ne']
    ring

-- The constant coordinate has exactly the prescribed mean and zero residual.
example {L : ℝ} (hL : L ≠ 0) (b α : ℝ) (h ω : ℝ → ℝ) (d : ℕ) :
    IsSolution L b h ω d (α, lp.single 2 0 b) := by
  have hc : cosineProfile L d (lp.single 2 0 b) = fun _ => b := by
    funext x
    simp [cosineProfile_single]
  unfold IsSolution
  rw [hc]
  exact ⟨contDiff_const, steadyResidual_const hL b h ω α⟩

-- A positive sine moment by itself does not put the threshold in the positive-strength regime.
example (h ω : ℝ → ℝ) {L b : ℝ} {n : ℕ} (hL : 0 < L) (hb : 0 < b) (hn : 0 < n)
    (hd : deriv h b < 0) (hM : 0 < sineMoment ω (2 * π * n / L)) :
    criticalStrength h ω L b n < 0 := by
  unfold criticalStrength
  exact div_neg_of_pos_of_neg (by positivity)
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hb hd) hL) hM)

-- Even when there are no tiles to check, a discontinuous function cannot be spiky.
example {u : ℝ → ℝ} (hu : ¬ Continuous u) (L sign : ℝ) : ¬ Spiky L 0 sign u :=
  fun hs => hu hs.1.continuous
