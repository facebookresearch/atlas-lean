/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt

/-!
# Power factor correction

## i. Overview

At a fixed measurement point in sinusoidal steady state, an ideal compensator supplies
reactive power `Qc` while the load draws active power `P` and reactive power `Q`. The net
reactive power is `Q - Qc`. We compare the ratios of active to apparent power at fixed
`P`, without assigning a separate sign to leading and lagging power factors.

## ii. Key results

* `powerFactor_lt_compensated_iff` gives the exact interval of strict improvement.
* `powerFactor_lt_compensated` covers partial and full cancellation.
* `powerFactor_eq_one_iff` characterizes unity power factor.

## iii. References

* [J. M. Fiore, *AC Electrical Circuit Analysis: A Practical Approach*
  (§7.3, equations 7.5 and 7.11 and the second worked example)][fiore2022ac].
-/

@[expose] public section

namespace PhyslibExt.Circuits.PowerFactorCorrection

/-- In the sinusoidal power triangle, active power `P` divided by apparent power for
reactive power `Q`. At zero apparent power Lean's division convention gives zero.

Source: [J. M. Fiore, *AC Electrical Circuit Analysis: A Practical Approach*
(§7.3, equations 7.5 and 7.11)][fiore2022ac]. -/
noncomputable def powerFactor (P Q : ℝ) : ℝ :=
  P / Real.sqrt (P ^ 2 + Q ^ 2)

/-- For fixed positive active power and nonnegative initial reactive power, subtracting
`Qc` from the reactive power strictly increases the power factor exactly when
`0 < Qc < 2 * Q`. This interval is derived here from the power triangle. -/
lemma powerFactor_lt_compensated_iff {P Q Qc : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) :
    powerFactor P Q < powerFactor P (Q - Qc) ↔ 0 < Qc ∧ Qc < 2 * Q := by
  have h (x : ℝ) : 0 < P ^ 2 + x ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hP) (sq_nonneg x)
  rw [powerFactor, powerFactor, div_lt_div_iff_of_pos_left hP
    (Real.sqrt_pos.mpr (h Q)) (Real.sqrt_pos.mpr (h (Q - Qc))),
    Real.sqrt_lt_sqrt_iff (h (Q - Qc)).le, add_lt_add_iff_left, sq_lt_sq,
    abs_of_nonneg hQ, abs_lt, lt_sub_comm, sub_neg_eq_add, sub_lt_self_iff, two_mul, and_comm]

/-- At fixed positive active power, supplying a positive amount of reactive power up to
and including the load's entire reactive demand strictly increases the power factor.
The hypotheses imply `0 < Q`. -/
lemma powerFactor_lt_compensated {P Q Qc : ℝ} (hP : 0 < P) (hc : 0 < Qc) (hle : Qc ≤ Q) :
    powerFactor P Q < powerFactor P (Q - Qc) := by
  have hQ := hc.trans_le hle
  exact (powerFactor_lt_compensated_iff hP hQ.le).mpr ⟨hc, hle.trans_lt (lt_two_mul_self hQ)⟩

/-- With positive active power, the power factor is one exactly when the net reactive
power is zero. -/
lemma powerFactor_eq_one_iff {P Q : ℝ} (hP : 0 < P) : powerFactor P Q = 1 ↔ Q = 0 := by
  have h := add_pos_of_pos_of_nonneg (sq_pos_of_pos hP) (sq_nonneg Q)
  rw [powerFactor, div_eq_one_iff_eq (Real.sqrt_pos.mpr h).ne', eq_comm,
    Real.sqrt_eq_iff_eq_sq h.le hP.le, add_eq_left, sq_eq_zero_iff]

end PhyslibExt.Circuits.PowerFactorCorrection
