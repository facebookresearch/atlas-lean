/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.CortexSTNGPe.LinearModes
import Mathlib.Tactic.FinCases

/-!
# Controls for the common-lag cortex–STN–GPe model

A family of four-sigmoid fixed points realizes variable cortical gain with the same rates.
Tests exercise the true history equation, zero-lag matrix and exponential solutions, including
a positive frequency close to threshold, and distinguish the two printed formulas from the
actual roots and coefficients. None is a fit to physiological parameters.
-/

namespace DomainsTest.Biology.Neuroscience.CortexSTNGPe

open Domains.Biology.Neuroscience.CortexSTNGPe MathlibExt.Analysis.ODE.DelayInstability Complex

noncomputable section

private def circuit (g : ℝ) (hg : 0 < g) : Params where
  tau := 1
  tau_pos := one_pos
  baseline := ![1, 1, 1, 2 / (1 + Real.exp (2 * g))]
  maximum := fun _ => 2
  baseline_pos := by intro i; fin_cases i <;> dsimp <;> positivity
  baseline_lt := by
    intro i
    fin_cases i <;> dsimp <;> try norm_num
    exact (div_lt_iff₀ (by positivity)).2 (by linarith [Real.exp_pos (2 * g)])
  cs := 2
  gs := 2
  sg := 2
  gg := 1
  cc := g
  weights_pos := ⟨by norm_num, by norm_num, by norm_num, by norm_num, hg⟩
  cortex := g
  striatal := 1

private theorem balanced (g : ℝ) (hg : 0 < g) : IsEquilibrium (circuit g hg) (fun _ => 1) := by
  intro i
  have hi : input (circuit g hg) (fun _ => 1) = ![0, 0, 0, g] := by
    funext j
    fin_cases j <;> norm_num [input, weights, circuit, dotProduct, Fin.sum_univ_succ]
  rw [hi]
  fin_cases i <;> dsimp [response, circuit] <;> norm_num
  rw [show -(4 * g) / 2 = -(2 * g) by ring, Real.exp_neg]
  have he := Real.exp_pos (2 * g)
  field_simp [he.ne', (show 1 + Real.exp (2 * g) ≠ 0 by positivity)]
  ring

private theorem balanced_solution (g : ℝ) (hg : 0 < g) (T : ℝ) (hT : 0 ≤ T) :
    IsSolution T (field (circuit g hg) hT) (ContinuousMap.const ℝ (fun _ => 1)) :=
  (constant_solution_iff _ hT _).2 (balanced g hg)

-- Here the delayed matrix has gains (-2,2,2,-1,-g,g), derived from the actual responses.
private theorem matrix_at_one (g : ℝ) (hg : 0 < g) :
    delayedMatrix (circuit g hg) (fun _ => 1) =
      !![0, -2, 2, 0; 2, -1, 0, 0; 0, 0, 0, -g; 0, 0, g, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [delayedMatrix, weights, slope, circuit]

-- At the actual equilibrium, p = -4 and c = -12 give both corrected coefficients.
private theorem corrected_quartic (z : ℂ) :
    (characteristicMatrix (circuit (Real.sqrt 12) (by positivity)) (fun _ => 1) 0 z).det =
      z ^ 4 + 5 * z ^ 3 + 25 * z ^ 2 + 51 * z + 78 := by
  rw [zero_delay_det]
  simp only [matrix_at_one]
  norm_num [circuit]

private theorem feedforward_independent (b : ℂ) :
    (circuitMatrix (5 / 4) (3 / 7) (-2) b 2 (-1) (-3) 4).det = 6558613 / 614656 := by
  rw [det_circuitMatrix]
  norm_num

private theorem printed_constant_fails :
    (characteristicMatrix (circuit (Real.sqrt 12) (by positivity)) (fun _ => 1) 0 0).det ≠ 54 := by
  rw [corrected_quartic]
  norm_num

private theorem threshold_excluded : ¬ ∃ ω > 0, ∃ T ≥ 0, corticalFactor 1 (-1) ω T = 0 := by
  rw [exists_cortical_frequency_iff (by norm_num) (by norm_num)]
  norm_num

-- Near threshold the required phase has positive sine and negative cosine.
private theorem near_threshold :
    corticalFactor 1 (-(5 / 4)) (1 / 2) (Real.arccos (-(3 / 5))) = 0 := by
  apply (cortical_root_iff (by norm_num) (by norm_num) (by norm_num) (Real.arccos_nonneg _)).2
  refine ⟨by norm_num, 0, ?_⟩
  norm_num

private theorem printed_phase_fails :
    corticalFactor 1 (-(5 / 4)) (1 / 2) (Real.arcsin (4 / 5)) ≠ 0 := by
  intro h
  obtain ⟨_, j, hj⟩ := (cortical_root_iff (by norm_num) (by norm_num) (by norm_num)
    (Real.arcsin_nonneg.mpr (by norm_num))).1 h
  norm_num at hj
  have hcos := congrArg Real.cos hj
  rw [show 2 * Real.pi * (j : ℝ) = (j : ℤ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi, Real.cos_arccos (by norm_num) (by norm_num)] at hcos
  linarith [Real.cos_arcsin_nonneg (4 / 5)]

-- At a four-sigmoid equilibrium above threshold the cortical phase gives a full mode.
private theorem near_threshold_mode : ∃ v : Fin 4 → ℂ, v ≠ 0 ∧ IsSolution (Real.arccos (-(3 / 5)))
    (linearField (circuit (Real.sqrt (5 / 4)) (by positivity)) (Real.arccos_nonneg _) (fun _ => 1))
    (expSolution (((1 / 2 : ℝ) : ℂ) * I) v) := by
  have hc : delayedMatrix (circuit (Real.sqrt (5 / 4)) (by positivity)) (fun _ => 1) 2 3 *
      delayedMatrix (circuit (Real.sqrt (5 / 4)) (by positivity)) (fun _ => 1) 3 2 = -(5 / 4) := by
    rw [matrix_at_one]
    change -Real.sqrt (5 / 4) * Real.sqrt (5 / 4) = -(5 / 4)
    rw [neg_mul, ← sq, Real.sq_sqrt (by norm_num)]
  apply mode_of_cortical_phase _ (balanced _ _) (Real.arccos_nonneg _) (ω := 1 / 2) (by norm_num) 0
  all_goals rw [hc]; norm_num [circuit]

-- The singular branch Q = -p is not disposable: at s=ω=1, q=-1, p=a=-2 the
-- unsquared STN–GPe equation holds, although (Q+p) vanishes in a phase denominator.
private theorem singular_stn_phase :
    let X := (1 : ℂ) + I
    let q := Complex.exp (-(Real.pi : ℂ) * I)
    X ^ 2 - (-2) * X * q - (-2) * q ^ 2 = 0 := by
  rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num [add_sq]
  ring
end

end DomainsTest.Biology.Neuroscience.CortexSTNGPe
