/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.DelayedStemCellStability
import Mathlib.Tactic.NormNum

/-! Exact tests for the equations, imaginary phase, and varying-coefficient crossing sign. -/

open Filter
open scoped Topology

namespace DomainsTest.Biology.Dynamics.DelayedStemCells

open Domains.Biology.Dynamics.DelayedStemCells

private noncomputable def q : Recruitment where
  beta x := 2 * Real.exp (-x)
  continuousOn := (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
  positive _ _ := mul_pos (by norm_num) (Real.exp_pos _)
  decreasing _ _ _ _ h := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg h)) (by norm_num)
  vanishes := by
    have hn : Tendsto (fun x : ℝ => -x) atTop atBot := tendsto_neg_atTop_atBot
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_atBot.comp hn).const_mul (2 : ℝ)

-- At zero delay the branch has N=S, not twice S. This uses a nontrivial equilibrium.
example : Equilibrium q 1 0 (Real.log 2, Real.log 2) := by
  apply (equilibrium_iff q 1 0 (by norm_num) _).mpr
  right
  refine ⟨Real.log_pos (by norm_num), ?_, ?_⟩
  · norm_num [q, gain, survival, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  · norm_num [gain, survival]

-- With survival 3/4, the gain is 1/2 and the resting fraction is 2/3.
example : Equilibrium q (1 / 2) (2 * Real.log (4 / 3))
    (Real.log 2, (2 / 3) * Real.log 2) := by
  have hs : survival (1 / 2) (2 * Real.log (4 / 3)) = 3 / 4 := by
    unfold survival
    rw [show (1 / 2 : ℝ) * (2 * Real.log (4 / 3)) = Real.log (4 / 3) by ring,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)]
    norm_num
  apply (equilibrium_iff q _ _ (by norm_num) _).mpr
  right
  refine ⟨Real.log_pos (by norm_num), ?_, ?_⟩
  · norm_num [q, gain, hs, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  · norm_num [gain, hs]

-- Half survival does not mean half gain. The current and delayed populations differ.
example : drift q 1 (Real.log 2) (0, 3) (Real.log 2, 4) = (2, -5) := by
  norm_num [drift, q, survival, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

-- The current and delayed cross terms both carry N·β′, not S·β′ or β′ alone.
example : linearizedDrift q 1 (Real.log 2) (Real.log 2) 2 (-2) (1, 3) (2, 4) = (-3, -6) := by
  norm_num [linearizedDrift, q, survival, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

example : extinctionFunctional 1 3 (fun _ => 7) (fun _ => 2) 5 = 7 + 12 * Real.exp (-3) := by
  norm_num [extinctionFunctional, survival, intervalIntegral.integral_const, smul_eq_mul]
  ring

example : fullCharacteristic 1 2 4 (1 / 2) 0 3 = 8 ∧
    characteristic 3 4 0 1 = 0 := by
  norm_num [fullCharacteristic, characteristic]

private theorem frequency_three_five : frequency 3 (-5) = 4 := by
  unfold frequency
  norm_num
  convert Real.sqrt_sq (show 0 ≤ (4 : ℝ) by norm_num) using 1
  norm_num

-- A nonzero-frequency root sees both components, and the principal phase
-- is strictly obtuse. At the same positive magnitude the cosine reflected
-- through 2π has the wrong sine sign.
example : frequency 3 (-5) = 4 ∧ Real.pi / 2 < Real.arccos (3 / (-5 : ℝ)) ∧
    characteristic 3 (-5) (branchDelay 3 (-5) 0) (4 * Complex.I) = 0 := by
  have hp := principal_phase (A := 3) (B := -5) (by norm_num) (by norm_num)
  have h := imaginary_at_branchDelay (A := 3) (B := -5) (by norm_num) (by norm_num) 0
  rw [frequency_three_five] at h
  exact ⟨frequency_three_five, hp.2.1, by simpa using h⟩

-- The k=1 delay includes a full extra turn, not just the principal phase.
-- At 4i it is a root, and its derivative is nonzero with real part 1+3τ.
example : let τ := branchDelay 3 (-5) 1
    τ = (Real.arccos (3 / (-5 : ℝ)) + 2 * Real.pi) / 4 ∧
    characteristic 3 (-5) τ ((↑(4 : ℝ) : ℂ) * Complex.I) = 0 ∧
    ∃ D : ℂ, HasDerivAt (characteristic 3 (-5) τ) D ((↑(4 : ℝ) : ℂ) * Complex.I) ∧
      D.re = 1 + 3 * τ ∧ D ≠ 0 := by
  intro τ
  have hA : (0 : ℝ) < 3 := by norm_num
  have hB : (-5 : ℝ) < -3 := by norm_num
  have hτ : 0 ≤ τ := ((branchDelay_order hA hB 1).1.trans_le (branchDelay_order hA hB 1).2).le
  have hr : characteristic 3 (-5) τ ((↑(4 : ℝ) : ℂ) * Complex.I) = 0 :=
    (imaginary_iff_branch hA hB hτ (by norm_num)).mpr ⟨frequency_three_five.symm, 1, rfl⟩
  refine ⟨?_, hr, ?_⟩
  · dsimp only [τ]
    rw [branchDelay, frequency_three_five]
    norm_num
  · obtain ⟨D, hD, hre, hne⟩ := imag_root_simple hA hτ hr
    exact ⟨D, hD, by simpa only [mul_comm τ (3 : ℝ)] using hre, hne⟩

-- The correction is -A·B′, not -B·A′. Choose unequal slopes so the
-- two formulas give different values even before dividing by the norm.
example : crossingNumerator 3 (-5) 2 7 1 = -156 := by
  norm_num [crossingNumerator]

-- The multiplicity at the extinction threshold is not inferred from the
-- mere vanishing of the quasi-polynomial; its root derivative is nonzero.
example : HasDerivAt (characteristic 2 2 1) 3 0 := by
  convert characteristic_hasDerivAt 2 2 1 0 using 1
  norm_num

end DomainsTest.Biology.Dynamics.DelayedStemCells
