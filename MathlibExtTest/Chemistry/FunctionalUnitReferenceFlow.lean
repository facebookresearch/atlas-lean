/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Chemistry.FunctionalUnitReferenceFlow
import Mathlib.Tactic.NormNum

/-!
# Tests for the functional unit and reference flow

The instance `s = 6`, `u = 2` has reference flow `3`: the tests check positivity of
`6 / 2`, unique existence of the nonnegative solution of `2 * r = 6`, the
characterization of solutions at `r = 3` (which holds and identifies `3` as the flow)
and at `r = 2` (which fails and shows `2` is not the flow). A second system with
`v = 3` has flow `2`: the tests check that distinct coefficients give distinct flows
in both directions, and that equal coefficients (`v = 2`) give equal flows.

Sources: WRI and WBCSD, *Product Life Cycle Accounting and Reporting Standard* (2011),
§§6.2 and 6.3.2, “Defining the unit of analysis” (the quotient is the proportional,
single-service case); *Foundations of Chemical and Biological Engineering I*,
“Life Cycle Assessment”, Step 1: Goal Definition and Scoping, paint and shopping-bag examples,
https://pressbooks.bccampus.ca/chbe220/chapter/life-cycle-assessment/.
-/

namespace MathlibExtTest.Chemistry.FunctionalUnitReferenceFlow

/-- Main instance: required service `6`, service per product `2`. -/
private theorem hmain :
    0 < (6 : ℝ) / 2 ∧
    (∃! r : ℝ, 0 ≤ r ∧ (2 : ℝ) * r = 6) ∧
    (∀ r : ℝ, (0 ≤ r ∧ (2 : ℝ) * r = 6) ↔ r = (6 : ℝ) / 2) ∧
    ∀ v : ℝ, 0 < v → ((6 : ℝ) / 2 ≠ (6 : ℝ) / v ↔ (2 : ℝ) ≠ v) :=
  MathlibExt.Chemistry.functionalUnit_referenceFlow (6 : ℝ) (2 : ℝ)
    (by norm_num) (by norm_num)

/-- The reference flow `6 / 2` is positive. -/
private theorem test_pos : 0 < (6 : ℝ) / 2 := hmain.1

/-- There is exactly one nonnegative solution of `2 * r = 6`. -/
private theorem test_exists : ∃! r : ℝ, 0 ≤ r ∧ (2 : ℝ) * r = 6 := hmain.2.1

/-- The characterization at `r = 3`. -/
private theorem test_char_three :
    ((0 : ℝ) ≤ 3 ∧ (2 : ℝ) * 3 = 6) ↔ (3 : ℝ) = 6 / 2 :=
  hmain.2.2.1 3

/-- The value `3` delivers the required service, so it is the reference flow. -/
private theorem test_value : (3 : ℝ) = 6 / 2 :=
  (hmain.2.2.1 3).mp ⟨by norm_num, by norm_num⟩

/-- The value `2` does not deliver the required service, so it is not the flow. -/
private theorem test_not_value : (2 : ℝ) ≠ 6 / 2 :=
  mt (hmain.2.2.1 2).mpr (by norm_num : ¬((0 : ℝ) ≤ 2 ∧ (2 : ℝ) * 2 = 6))

/-- Distinct coefficients give distinct reference flows. -/
private theorem test_ne : (6 : ℝ) / 2 ≠ 6 / 3 ↔ (2 : ℝ) ≠ 3 :=
  hmain.2.2.2 3 (by norm_num)

/-- The two systems' reference flows differ. -/
private theorem test_flows_differ : (6 : ℝ) / 2 ≠ 6 / 3 :=
  (hmain.2.2.2 3 (by norm_num)).mpr (by norm_num)

/-- Distinct reference flows imply distinct coefficients. -/
private theorem test_coeffs_differ : (2 : ℝ) ≠ 3 :=
  (hmain.2.2.2 3 (by norm_num)).mp (by norm_num)

/-- Equal coefficients give equal reference flows. -/
private theorem test_eq : (6 : ℝ) / 2 ≠ 6 / 2 ↔ (2 : ℝ) ≠ 2 :=
  hmain.2.2.2 2 (by norm_num)

/-- The comparison is false for equal coefficients. -/
private theorem test_eq_false : ¬((6 : ℝ) / 2 ≠ 6 / 2) :=
  mt (hmain.2.2.2 2 (by norm_num)).mp (not_not_intro (rfl : (2 : ℝ) = 2))

end MathlibExtTest.Chemistry.FunctionalUnitReferenceFlow
