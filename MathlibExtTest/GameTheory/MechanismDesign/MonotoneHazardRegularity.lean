/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.MonotoneHazardRegularity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Unit uniform hazard and the endpoint convention -/

open Set MeasureTheory MathlibExt.GameTheory.MechanismDesign.SingleParameter

private theorem uniform_normalized : ∫ _ in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp

-- A nondecreasing hazard implies strict regularity below the right endpoint.
example : StrictMonoOn (virtualValue (fun _ => 1) 0 1 uniform_normalized) (Ico 0 1) := by
  apply strictMonoOn_virtualValue_of_monotoneOn_hazard
  · intro _ _; norm_num
  · intro t ht
    simpa using sub_pos.mpr ht.2
  · intro x hx y hy hxy
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, one_div]
    exact inv_anti₀ (sub_pos.mpr hy.2) (sub_le_sub_left hxy 1)

-- Extending the hazard by Lean's totalized division at the right endpoint need not be monotone.
example : ¬ MonotoneOn (fun t : ℝ => 1 / (1 - t)) (Icc 0 1) := by
  intro h
  have h' := h (a := 0) (b := 1) (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by norm_num)
  norm_num at h'

/-! A truncated Pareto law on `[0,4]` has normalized density `5/(4(1+t)²)`.
Its virtual value is strictly increasing, but its hazard falls from `5/4` at zero
to `5/6` at one. All formulas below use the same density. -/

private noncomputable def dens (t : ℝ) : ℝ := (5/4) / (1+t)^2
private theorem denint {t : ℝ} (ht : 0 ≤ t) :
    ∫ u in (0 : ℝ)..t, dens u = (5/4 : ℝ) * (1 - (1+t)⁻¹) := by
  let F : ℝ → ℝ := fun u => (5/4) * (1-(1+u)⁻¹)
  have hd : ∀ x ∈ uIcc 0 t, HasDerivAt F (dens x) x := by
    intro x hx
    rw [uIcc_of_le ht] at hx
    have hz : 1+x ≠ 0 := by linarith [hx.1]
    have h := (((hasDerivAt_id x).const_add 1).inv hz).const_sub 1 |>.const_mul (5/4 : ℝ)
    convert h using 1 <;> simp [F, dens, id, div_eq_mul_inv]
  have hi : IntervalIntegrable dens volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    apply continuousOn_const.div ((continuous_const.add continuous_id).pow 2).continuousOn
    intro x hx
    apply pow_ne_zero
    change 1 + x ≠ 0
    linarith [hx.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [F]
private theorem normD : ∫ u in (0 : ℝ)..4, dens u = 1 := by rw [denint (by norm_num)]; norm_num
private theorem phiD {t : ℝ} (ht : 0 ≤ t) :
    virtualValue dens 0 4 normD t = (t^2+2*t-4)/5 := by
  rw [virtualValue, denint ht]
  unfold dens
  field_simp [show 1+t ≠ 0 by linarith]
  ring
example : StrictMonoOn (virtualValue dens 0 4 normD) (Icc 0 4) := by
  intro x hx y hy hxy
  rw [phiD hx.1, phiD hy.1]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy.le) (add_nonneg hx.1 hy.1)]
example : ¬ MonotoneOn (fun t : ℝ => dens t / (1 - ∫ u in (0 : ℝ)..t, dens u)) (Ico 0 4) := by
  intro h
  have hv := h (a := 0) (b := 1) (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by norm_num)
  dsimp only at hv
  rw [denint (t:=0) (by norm_num), denint (t:=1) (by norm_num)] at hv
  norm_num [dens] at hv
