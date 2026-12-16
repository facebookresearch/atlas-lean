/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Circuits.PowerFactorCorrection

@[expose] public section

open PhyslibExt.Circuits.PowerFactorCorrection

namespace PhyslibExtTest.Circuits.PowerFactorCorrection

-- Check the power-triangle formula with the original load and a partial correction.
example : (3 : ℝ) / Real.sqrt (3 ^ 2 + 4 ^ 2) < 3 / Real.sqrt (3 ^ 2 + (4 - 2) ^ 2) :=
  powerFactor_lt_compensated (P := 3) (Q := 4) (Qc := 2) (by norm_num) (by norm_num) (by norm_num)

-- Full cancellation is included and attains unity.
example {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    powerFactor P Q < powerFactor P (Q - Q) ∧ powerFactor P (Q - Q) = 1 :=
  ⟨powerFactor_lt_compensated hP hQ le_rfl, (powerFactor_eq_one_iff hP).mpr (sub_self Q)⟩

-- A small overshoot reverses the sign of the reactive power but still improves the ratio.
example : powerFactor 3 4 < powerFactor 3 (4 - 6) := by
  rw [powerFactor_lt_compensated_iff (by norm_num) (by norm_num)]
  norm_num

-- Both endpoints of the strict improvement interval preserve the original power factor.
example (P Q : ℝ) : powerFactor P (Q - 0) = powerFactor P Q := by rw [sub_zero]

example (P Q : ℝ) : powerFactor P (Q - 2 * Q) = powerFactor P Q := by
  rw [two_mul, ← sub_sub, sub_self, zero_sub, powerFactor, powerFactor, neg_sq]

-- Beyond twice the initial demand there is no strict improvement.
example {P Q Qc : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (hc : 2 * Q < Qc) :
    ¬ powerFactor P Q < powerFactor P (Q - Qc) := by
  rw [powerFactor_lt_compensated_iff hP hQ]
  exact fun h => hc.asymm h.2

end PhyslibExtTest.Circuits.PowerFactorCorrection
