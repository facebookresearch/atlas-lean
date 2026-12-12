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
