/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.HamiltonFecunditySensitivity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Regression tests for Hamilton's fecundity sensitivity -/

namespace DomainsTest.Biology.Ecology.HamiltonFecunditySensitivity

open Filter Finset Real Topology
open WantedExt.Biology.Ecology.HamiltonForceOfSelectionWanted

private noncomputable def p (_ : ℕ) : ℝ := 1 / 2
private def m (x : ℕ) : ℝ := if x = 2 then 4 else 0

private theorem ha : (2 : ℕ) ∈ Icc 1 2 := by decide

private theorem hsurv : survivorship p 2 = 1 / 4 := by
  rw [show p = (fun _ ↦ (1 / 2 : ℝ)) from rfl, survivorship_const]
  norm_num

private theorem lotka_update (ε s : ℝ) :
    lotkaSum 2 p (Function.update m 2 (m 2 + ε)) s = exp (-(s * 2)) * (1 + ε / 4) := by
  have hzero (x : ℕ) (_ : x ∈ Icc 1 2) (hx : x ≠ 2) :
      Function.update m 2 (m 2 + ε) x = 0 := by
    rw [Function.update_of_ne hx]
    simp [m, hx]
  rw [(lotkaSum_generationTime_of_single_fecundity 2 p _ s 2 ha hzero).1,
    hsurv, Function.update_self]
  push_cast
  norm_num [m]
  ring

-- Independently solve the one-fertile-age equation: the age-two factor is 1/4 and
-- changing fecundity from 4 to 4 + ε gives the root log(1 + ε/4)/2, of slope 1/8.
example : (fun ε : ℝ ↦ log (1 + ε / 4) / 2) 0 = 0 ∧
    (∀ᶠ ε in 𝓝 0, lotkaSum 2 p (Function.update m 2 (m 2 + ε)) (log (1 + ε / 4) / 2) = 1) ∧
    HasDerivAt (fun ε : ℝ ↦ log (1 + ε / 4) / 2) (1 / 8) 0 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · filter_upwards [eventually_gt_nhds (show (-4 : ℝ) < 0 by norm_num)] with ε hε
    have hpos : 0 < 1 + ε / 4 := by linarith
    rw [lotka_update, show -(log (1 + ε / 4) / 2 * 2) = -log (1 + ε / 4) by ring,
      exp_neg, exp_log hpos, inv_mul_cancel₀ hpos.ne']
  · have hlin : HasDerivAt (fun ε : ℝ ↦ 1 + ε / 4) (1 / 4) 0 :=
      ((hasDerivAt_id (0 : ℝ)).div_const 4).const_add 1
    have hlog := (hasDerivAt_log (show (1 : ℝ) + 0 / 4 ≠ 0 by norm_num)).comp 0 hlin
    convert hlog.div_const (2 : ℝ) using 1 <;> norm_num [Function.comp_def]

-- The public theorem takes the same fixture and returns the independently computed slope.
example : ∃ R : ℝ → ℝ, R 0 = 0 ∧
    (∀ᶠ ε in 𝓝 0, lotkaSum 2 p (Function.update m 2 (m 2 + ε)) (R ε) = 1) ∧
    HasDerivAt R (1 / 8) 0 := by
  have hzero (x : ℕ) (_ : x ∈ Icc 1 2) (hx : x ≠ 2) : m x = 0 := by simp [m, hx]
  have h := lotkaSum_generationTime_of_single_fecundity 2 p m 0 2 ha hzero
  have hS : lotkaSum 2 p m 0 = 1 := by rw [h.1, hsurv]; norm_num [m]
  have hT : generationTime 2 p m 0 = 2 := by rw [h.2, hS]; norm_num
  have hp (x : ℕ) : 0 < p x := by norm_num [p]
  have hm (x : ℕ) : 0 ≤ m x := by by_cases hx : x = 2 <;> norm_num [m, hx]
  obtain ⟨R, hR0, hR, hD⟩ := hasDerivAt_root_fecundity 2 p m hp hm
    ⟨2, ha, by norm_num [m]⟩ 0 hS 2 ha
  refine ⟨R, hR0, hR, ?_⟩
  convert hD using 1
  norm_num [hsurv, hT]

end DomainsTest.Biology.Ecology.HamiltonFecunditySensitivity
