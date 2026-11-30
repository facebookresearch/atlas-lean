/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.ColeParadox
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for Cole's paradox

For one offspring per year and growth factor two, the perennial series is
`1/2 + 1/4 + ⋯ = 1`. An annual with growth factor two matches the perennial's rate,
whereas an annual with growth factor three has a strictly higher rate.
-/

namespace DomainsTest.Biology.Ecology.ColeParadox

open WantedExt.Biology.Ecology.ColeParadoxWanted

private theorem hasSum_perennial_one :
    HasSum (fun x : ℕ ↦ (1 : ℝ) * (2 : ℝ)⁻¹ ^ (x + 1)) 1 := by
  convert hasSum_geometric_two.mul_left (2 : ℝ)⁻¹ using 1
  · ext x
    simp only [one_mul, one_div, pow_succ']
  · norm_num

-- Compute the nonmatching case without the theorem under test.
example : Real.log (3 : ℝ) = Real.log 2 ↔ (3 : ℝ) = 1 + 1 := by
  have hlog : Real.log (2 : ℝ) < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  norm_num [hlog.ne']

example : Real.log (1 + 1 : ℝ) = Real.log 2 :=
  (log_annual_eq_log_perennial_iff (by norm_num) (by norm_num) (by norm_num)
    hasSum_perennial_one).mpr rfl

end DomainsTest.Biology.Ecology.ColeParadox
