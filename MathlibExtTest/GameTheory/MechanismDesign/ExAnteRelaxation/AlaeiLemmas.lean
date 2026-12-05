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
open AnonymousPricingConstant (R RDeriv)

-- One unit of capacity fixes a unique interior threshold.
example : 1 < alaeiThreshold ∧ alaeiThreshold < 2 ∧ alaeiQ alaeiThreshold = 1 :=
  ⟨one_lt_alaeiThreshold, alaeiThreshold_lt_two, alaeiQ_alaeiThreshold⟩
example {p : ℝ} (hp : 1 < p) (h : alaeiQ p = 1) : p = alaeiThreshold := eq_alaeiThreshold hp h
example : 2 ≤ alaeiRho := two_le_alaeiRho
example : R 2 - alaeiQ 2 ≥ 0 := alaeiV_sub_alaeiQ_nonneg (by norm_num)

/-! ### Values at an interior price -/

example : R 2 = 2 * log (4 / 3) := by rw [R]; norm_num

example : RDeriv 2 = log (4 / 3) - 2 / 3 := by rw [RDeriv]; norm_num

example : alaeiDensity 2 = -(log (4 / 3) - 2 / 3) / 2 := by
  rw [alaeiDensity, RDeriv]; norm_num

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

example : R 1 = 0 := by simp [R]

-- The derivative formula at `0` is `2`, a value of the formula only.
example : RDeriv 0 = 2 := by rw [RDeriv]; norm_num

-- Division by zero gives zero: the density and the identity `-alaeiDensity p = RDeriv p / p` are
-- both `0` at `p = 0`, and the coefficient `(p - 1)/p` of `alaeiW` vanishes at `p = 0`.
example : alaeiDensity 0 = 0 ∧ RDeriv 0 / 0 = 0 := by simp [alaeiDensity]
example (x : ℝ) : alaeiW 0 x = R 0 - alaeiQ 0 - R x + alaeiQ x := by simp [alaeiW]

-- The logarithm of a negative number is that of its absolute value: at `1/2` the argument of the
-- logarithm in `R` is `-1/3`, and `R (1/2) = (log (1/3)) / 2`.
example : R (1 / 2) = log (1 / 3) / 2 := by
  rw [R, show ((1 / 2 : ℝ) ^ 2 / ((1 / 2) ^ 2 - 1)) = -(1 / 3) by norm_num, log_neg_eq_log]
  ring

/-! ### The parallel functions are gone

The source's `V` and its derivative formula are the canonical `AnonymousPricingConstant.R` and
`AnonymousPricingConstant.RDeriv`; this library exports no second name for them. -/

/-- error: Unknown identifier `ExAnteRelaxation.alaeiV` -/
#guard_msgs in
#check ExAnteRelaxation.alaeiV

/-- error: Unknown identifier `ExAnteRelaxation.alaeiDeriv` -/
#guard_msgs in
#check ExAnteRelaxation.alaeiDeriv

/-- error: Unknown identifier `ExAnteRelaxation.alaeiV_eq_R` -/
#guard_msgs in
#check ExAnteRelaxation.alaeiV_eq_R

-- The capacity is not an alias of the series: it is a different function on `(-∞, 1]`.
example : alaeiQ ≠ AnonymousPricingConstant.Q := fun h => by
  have h1 := congrFun h 1
  rw [alaeiQ_of_le_one le_rfl, AnonymousPricingConstant.Q, one_pow, inv_one, sub_self, log_zero,
    li2PowerSeries_one] at h1
  nlinarith [pi_pos]

/-! ### The price hypotheses are needed -/

private theorem log_neg_third : log ((1 / 2 : ℝ) ^ 2 / ((1 / 2) ^ 2 - 1)) = -log 3 := by
  rw [show ((1 / 2 : ℝ) ^ 2 / ((1 / 2) ^ 2 - 1)) = -(3⁻¹) by norm_num, log_neg_eq_log, log_inv]

private theorem log_three_pos : 0 < log 3 := log_pos (by norm_num)

private theorem log_three_lt : log 3 < 8 / 3 := by
  have := log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
  linarith

-- `Q' = V'/p` fails at `p = 1/2`: there `Q` is `0` nearby, but `V'(1/2) / (1/2) ≠ 0`.
example : ¬ HasDerivAt alaeiQ (RDeriv (1 / 2) / (1 / 2)) (1 / 2) := by
  intro h
  have h0 : HasDerivAt alaeiQ 0 (1 / 2) := by
    refine (hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with x hx
    exact alaeiQ_of_le_one hx.le
  have hval : RDeriv (1 / 2) = 8 / 3 - log 3 := by
    rw [RDeriv, log_neg_third]; norm_num; ring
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
example : ¬ ((3 - 1) / 3 * exp (R 3 - R 2) ≤ ((2 : ℝ) - 1) / 2) := by
  have h3 : R 3 = log ((9 / 8) ^ 3) := by rw [R, log_pow]; norm_num
  have h2 : R 2 = log ((4 / 3) ^ 2) := by rw [R, log_pow]; norm_num
  rw [h3, h2, exp_sub, exp_log (by norm_num), exp_log (by norm_num)]
  norm_num

-- The limit form of Lemma 3.6 fails at `p = 1/2`.
example :
    R (1 / 2) - alaeiQ (1 / 2) - (1 / 2 - 1) / (1 / 2) * (exp (R (1 / 2)) - 1) < 0 := by
  have hV : R (1 / 2) = -(log 3 / 2) := by rw [R, log_neg_third]; ring
  rw [alaeiQ_of_le_one (by norm_num), hV]
  have hneg : -(log 3 / 2) < 0 := by linarith [log_three_pos]
  have := Real.exp_lt_one_iff.2 hneg
  norm_num
  linarith
