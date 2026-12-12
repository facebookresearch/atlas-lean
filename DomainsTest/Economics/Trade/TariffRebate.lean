/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Trade.TariffRebate
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic

/-!
# Tests for the tariff with revenue rebate
-/

open MeasureTheory Real Set Domains.Economics.Trade.TariffRebate

-- A concrete instance from the source's primitives: `L = 1`, `H = 2`, `c_q = 0`, `θ_q = 1/2`,
-- `f_q = 1`, `N^R = N^P = 1`, with income `0` in `R` and `1` in `P`.
private noncomputable def M0 : Model :=
  Model.ofPrimitives 1 2 0 0 (1 / 2) (1 / 2) 1 1 1 1 (Measure.dirac 0) (Measure.dirac 1)

private theorem hM0 : M0.Assumptions :=
  Model.assumptions_ofPrimitives (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- Break-even sales are `x_q = f_q q / θ_q`: `x_L = 2`, `x_H = 4`.
example : M0.xL = 2 ∧ M0.xH = 4 := by
  simp only [M0, Model.ofPrimitives]; norm_num

-- With a point-mass income distribution the rebate condition (R) is a fixed point at that income.
example (T r nL nH : ℝ) :
    M0.RebateEq T r nL nH ↔ r = T * M0.taxedShareL T r nL nH 0 := by
  simp [Model.RebateEq, M0, Model.ofPrimitives]

-- Part 1 on the concrete instance: any solution of (R) at `T = 1` lies strictly in `(0, 1)`.
example {r : ℝ} (hr : M0.RebateEq 1 r 1 1) : r ∈ Ioo (0 : ℝ) 1 :=
  hM0.rebate_mem_Ioo one_pos one_pos one_pos hr

-- The comparison behind Part 2: scaling the low-quality weight by `u` and the high-quality weight
-- by `v > u` lowers the low-quality share, here `1/(1 + e^2) < 1/2`.
example : (1 : ℝ) * 1 / (1 * 1 + 1 * exp 2) < 1 / (1 + 1) :=
  Model.frac_lt one_pos one_pos one_pos (one_lt_exp_iff.mpr two_pos)

-- Part 2 on the concrete instance: at `n_L = n_H = 1` and income `0`, any solution of (R) at
-- `T = 1` gives a taxed low-quality share strictly below the untaxed share `1/2`.
example {r : ℝ} (hr : M0.RebateEq 1 r 1 1) : M0.taxedShareL 1 r 1 1 0 < 1 / 2 := by
  have h := hM0.taxedShareL_lt_shareL one_pos one_pos one_pos hr 0
  have e : M0.shareL 1 1 0 = 1 / 2 := by
    simp only [Model.shareL, Model.den, M0, Model.ofPrimitives, incomeEffect]
    have := exp_pos ((0 - 0) * 1 - 1 / 2 : ℝ)
    simp only [Real.one_rpow, one_mul]
    field_simp
    ring_nf
  rwa [e] at h


-- Part 3, resource identity, on the concrete instance: `2 n_L + 4 n_H = 2`.
example {T nL nH r : ℝ} (heq : M0.IsTariffEq T nL nH r) : 2 * nL + 4 * nH = 2 := by
  have h := hM0.resource_identity heq
  simp only [M0, Model.ofPrimitives] at h
  norm_num at h
  linarith

/-! ## An exact tariff equilibrium and its integrated benchmark

`L = 1`, `H = 2`, `θ_q = 1/2`, `x_q = 1`, `N^R = 4`, `N^P = 1`, constant income effects `1` and
point-mass incomes. With `a = log(5/2)`, `T = 6a/7` and `r = a/7`, the untaxed low share at
`(n_L, n_H) = (1, 4)` is `1/3` and the taxed one is `1/(1 + 2e^{T + r}) = 1/6`, so `r = T/6` and
both break-even conditions hold. The integrated equilibrium is `(5/2, 5/2)`, and it is the only
one; so `lt_of_isTariffEq` gives `5/2 < 4` and `1 < 5/2`. -/

private noncomputable def M1 : Model where
  L := 1
  H := 2
  θL := 1 / 2
  θH := 1 / 2
  xL := 1
  xH := 1
  NR := 4
  NP := 1
  φL := fun _ => 1
  φH := fun _ => 1
  GR := Measure.dirac 0
  GP := Measure.dirac 0

private theorem hM1 : M1.Assumptions where
  L_pos := by norm_num [M1]
  L_lt_H := by norm_num [M1]
  θL_mem := by norm_num [M1]
  θH_mem := by norm_num [M1]
  xL_pos := by norm_num [M1]
  xH_pos := by norm_num [M1]
  NR_pos := by norm_num [M1]
  NP_pos := by norm_num [M1]
  φL_pos := fun _ => by norm_num [M1]
  φH_pos := fun _ => by norm_num [M1]
  φL_cont := continuous_const
  φH_cont := continuous_const
  probR := (inferInstance : IsProbabilityMeasure (Measure.dirac (0 : ℝ)))
  probP := (inferInstance : IsProbabilityMeasure (Measure.dirac (0 : ℝ)))

private noncomputable def a1 : ℝ := Real.log (5 / 2)
private noncomputable def T1 : ℝ := 6 * a1 / 7
private noncomputable def r1 : ℝ := a1 / 7

private theorem four_rpow_half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num

private theorem shareL1 (y : ℝ) : M1.shareL 1 4 y = 1 / 3 := by
  simp only [Model.shareL, Model.den, M1, Real.one_rpow, four_rpow_half]; norm_num

private theorem shareH1 (y : ℝ) : M1.shareH 1 4 y = 2 / 3 := by
  simp only [Model.shareH, Model.den, M1, Real.one_rpow, four_rpow_half]; norm_num

private theorem taxedL1 (y : ℝ) : M1.taxedShareL T1 r1 1 4 y = 1 / 6 := by
  have he : exp (r1 * 2) = exp ((r1 - T1) * 1) * (5 / 2) := by
    rw [← Real.exp_log (show (0 : ℝ) < 5 / 2 by norm_num), ← Real.exp_add]
    congr 1; simp only [r1, T1, a1]; ring
  simp only [Model.taxedShareL, M1, Real.one_rpow, four_rpow_half, he]
  have := exp_pos ((r1 - T1) * 1)
  field_simp
  ring

private theorem tariffEq1 : M1.IsTariffEq T1 1 4 r1 := by
  refine ⟨one_pos, by norm_num, ?_, ?_, ?_⟩
  · unfold Model.RebateEq
    rw [show M1.GR = Measure.dirac 0 from rfl, integral_dirac, taxedL1]
    simp only [r1, T1]; ring
  · rw [show M1.GR = Measure.dirac 0 from rfl, show M1.GP = Measure.dirac 0 from rfl,
      integral_dirac, integral_dirac, shareL1, taxedL1]
    norm_num [M1]
  · rw [show M1.GR = Measure.dirac 0 from rfl, show M1.GP = Measure.dirac 0 from rfl,
      integral_dirac, integral_dirac, shareH1]
    unfold Model.taxedShareH
    rw [taxedL1]
    norm_num [M1]

private theorem sqrt_rpow (m : ℝ) : m ^ (1 / 2 : ℝ) = √m := by
  rw [Real.sqrt_eq_rpow]

private theorem integratedEq_iff1 {mL mH : ℝ} (hL : 0 < mL) (hH : 0 < mH) :
    M1.IsIntegratedEq mL mH ↔
      1 = 5 * ((√mL)⁻¹ / (√mL + √mH)) ∧ 1 = 5 * ((√mH)⁻¹ / (√mL + √mH)) := by
  have hnegL : mL ^ ((1 / 2 : ℝ) - 1) = (√mL)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hL.le, sqrt_rpow mL]
  have hnegH : mH ^ ((1 / 2 : ℝ) - 1) = (√mH)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hH.le, sqrt_rpow mH]
  simp only [Model.IsIntegratedEq, Model.den, M1, integral_dirac, hnegL, hnegH,
    sqrt_rpow mL, sqrt_rpow mH, mul_one, hL, hH, true_and]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private theorem integratedEq1 : M1.IsIntegratedEq (5 / 2) (5 / 2) := by
  rw [integratedEq_iff1 (by norm_num) (by norm_num)]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 / 2 by norm_num)
  have hp : 0 < √(5 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  constructor <;> field_simp <;> nlinarith

private theorem integratedEq1_unique (mL mH : ℝ) (h : M1.IsIntegratedEq mL mH) :
    mL = 5 / 2 ∧ mH = 5 / 2 := by
  have hL := h.1
  have hH := h.2.1
  obtain ⟨h1, h2⟩ := (integratedEq_iff1 hL hH).mp h
  have hp : 0 < √mL := Real.sqrt_pos.mpr hL
  have hq : 0 < √mH := Real.sqrt_pos.mpr hH
  have hsL := Real.sq_sqrt hL.le
  have hsH := Real.sq_sqrt hH.le
  field_simp at h1 h2
  have hpq : √mL = √mH := by nlinarith
  rw [hpq] at h1
  constructor <;> nlinarith

-- `lt_of_isTariffEq` on the exact instance: `n̄_H = 5/2 < 4 = n_H` and `n_L = 1 < 5/2 = n̄_L`.
example : (5 / 2 : ℝ) < 4 ∧ (1 : ℝ) < 5 / 2 :=
  hM1.lt_of_isTariffEq (by simp only [T1, a1]; positivity) tariffEq1 integratedEq1
    integratedEq1_unique
