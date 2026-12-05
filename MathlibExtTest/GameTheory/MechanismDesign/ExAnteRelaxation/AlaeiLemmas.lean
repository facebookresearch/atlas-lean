/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiLemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
open Real Set Filter Topology

-- One unit of capacity fixes a unique interior threshold.
example : 1 < alaeiThreshold ∧ alaeiThreshold < 2 ∧ alaeiQ alaeiThreshold = 1 :=
  ⟨one_lt_alaeiThreshold, alaeiThreshold_lt_two, alaeiQ_alaeiThreshold⟩
example {p : ℝ} (hp : 1 < p) (h : alaeiQ p = 1) : p = alaeiThreshold := eq_alaeiThreshold hp h
example : 2 ≤ alaeiRho := two_le_alaeiRho
example : alaeiV 2 - alaeiQ 2 ≥ 0 := alaeiV_sub_alaeiQ_nonneg (by norm_num)

/-! ### Values at an interior price -/

example : alaeiV 2 = 2 * log (4 / 3) := by rw [alaeiV_apply]; norm_num

example : alaeiDeriv 2 = log (4 / 3) - 2 / 3 := by rw [alaeiDeriv_apply]; norm_num

example : alaeiDensity 2 = -(log (4 / 3) - 2 / 3) / 2 := by
  rw [alaeiDensity, alaeiDeriv_apply]; norm_num

example : 0 ≤ alaeiW 2 3 := alaeiW_nonneg (by norm_num) (by norm_num)

example : alaeiW 2 2 = 0 := by simp [alaeiW]

-- The two capacities agree above `1`.
example : alaeiQ 2 = AnonymousPricingConstant.Q 2 := alaeiQ_eq_Q (by norm_num)

-- `Q 2 ≤ log (4/3) < 1 ≤ Q (1001/1000)`, so the threshold lies in `(1001/1000, 2)`.
example : alaeiQ 2 < 1 := by
  refine (alaeiQ_le one_lt_two).trans_lt ?_
  rw [log_lt_iff_lt_exp (by norm_num)]
  have := exp_one_gt_d9
  norm_num at this ⊢
  linarith

example : 1 ≤ alaeiQ (1001 / 1000) := by
  refine le_trans ?_ (half_log_le_alaeiQ (by norm_num))
  rw [le_div_iff₀ two_pos, one_mul, le_log_iff_exp_le (by norm_num)]
  have h2 : exp 2 < 8 := by
    have := exp_one_lt_d9
    have h : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    rw [h]; nlinarith [exp_pos 1]
  refine h2.le.trans ?_
  norm_num

/-! ### Boundary values: Lean's conventions, not the source's -/

-- The density is not integrable near `1`, so the Bochner integral is `0` at and below `1`.
example : alaeiQ 1 = 0 := alaeiQ_of_le_one le_rfl

example : alaeiQ (1 / 2) = 0 := alaeiQ_of_le_one (by norm_num)

-- Agreement can also occur outside the source domain: both totalized values vanish at zero.
example : alaeiQ 0 = 0 ∧ AnonymousPricingConstant.Q 0 = 0 := by
  refine ⟨alaeiQ_of_le_one (by norm_num), ?_⟩
  norm_num [AnonymousPricingConstant.Q, Real.li2PowerSeries_zero]

-- The canonical series `Q` takes a different value at `1`: `-π²/12`.
example : AnonymousPricingConstant.Q 1 = -(π ^ 2 / 12) ∧
    alaeiQ 1 ≠ AnonymousPricingConstant.Q 1 := by
  have hQ : AnonymousPricingConstant.Q 1 = -(π ^ 2 / 12) := by
    rw [AnonymousPricingConstant.Q, one_pow, inv_one, sub_self, log_zero, li2PowerSeries_one]
    ring
  refine ⟨hQ, ?_⟩
  rw [alaeiQ_of_le_one le_rfl, hQ]
  have := pi_pos
  intro h
  nlinarith

-- The source's `Q(1) = ∞` is the limit from the right.
example : Tendsto alaeiQ (𝓝[>] 1) atTop := tendsto_alaeiQ_nhdsGT_one

example : alaeiV 1 = 0 := by simp [alaeiV_apply]

-- The derivative formula at `0` is `2`, a value of the formula only.
example : alaeiDeriv 0 = 2 := by rw [alaeiDeriv_apply]; norm_num

/-! ### The price hypotheses are needed -/

private theorem log_neg_third : log ((1 / 2 : ℝ) ^ 2 / ((1 / 2) ^ 2 - 1)) = -log 3 := by
  rw [show ((1 / 2 : ℝ) ^ 2 / ((1 / 2) ^ 2 - 1)) = -(3⁻¹) by norm_num, log_neg_eq_log, log_inv]

private theorem log_three_pos : 0 < log 3 := log_pos (by norm_num)

private theorem log_three_lt : log 3 < 8 / 3 := by
  have := log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
  linarith

-- `Q' = V'/p` fails at `p = 1/2`: there `Q` is `0` nearby, but `V'(1/2) / (1/2) ≠ 0`.
example : ¬ HasDerivAt alaeiQ (alaeiDeriv (1 / 2) / (1 / 2)) (1 / 2) := by
  intro h
  have h0 : HasDerivAt alaeiQ 0 (1 / 2) := by
    refine (hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with x hx
    exact alaeiQ_of_le_one hx.le
  have hval : alaeiDeriv (1 / 2) = 8 / 3 - log 3 := by
    rw [alaeiDeriv_apply, log_neg_third]; norm_num; ring
  have := h.unique h0
  rw [hval] at this
  have := log_three_lt
  have : (8 / 3 - log 3) / (1 / 2 : ℝ) ≠ 0 := div_ne_zero (by linarith) (by norm_num)
  contradiction

-- The threshold characterization fails at `p = 1/2`.
example : alaeiQ (1 / 2) ≤ 1 ∧ ¬ alaeiThreshold ≤ 1 / 2 := by
  refine ⟨by rw [alaeiQ_of_le_one (by norm_num)]; norm_num, fun h => ?_⟩
  linarith [one_lt_alaeiThreshold]

-- The exponential form of Lemma 3.5 fails for the reversed prices `(3, 2)`.
example : ¬ ((3 - 1) / 3 * exp (alaeiV 3 - alaeiV 2) ≤ ((2 : ℝ) - 1) / 2) := by
  have h3 : alaeiV 3 = log ((9 / 8) ^ 3) := by rw [alaeiV_apply, log_pow]; norm_num
  have h2 : alaeiV 2 = log ((4 / 3) ^ 2) := by rw [alaeiV_apply, log_pow]; norm_num
  rw [h3, h2, exp_sub, exp_log (by norm_num), exp_log (by norm_num)]
  norm_num

-- The limit form of Lemma 3.6 fails at `p = 1/2`.
example :
    alaeiV (1 / 2) - alaeiQ (1 / 2) - (1 / 2 - 1) / (1 / 2) * (exp (alaeiV (1 / 2)) - 1) < 0 := by
  have hV : alaeiV (1 / 2) = -(log 3 / 2) := by rw [alaeiV_apply, log_neg_third]; ring
  rw [alaeiQ_of_le_one (by norm_num), hV]
  have hneg : -(log 3 / 2) < 0 := by linarith [log_three_pos]
  have := Real.exp_lt_one_iff.2 hneg
  norm_num
  linarith
