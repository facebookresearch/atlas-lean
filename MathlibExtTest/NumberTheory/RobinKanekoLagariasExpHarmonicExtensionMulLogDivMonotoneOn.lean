/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinKanekoLagariasExpHarmonicExtensionMulLogDivMonotoneOn
import Mathlib.Tactic.NormNum

/-!
# Tests for monotonicity of `e ^ H(x) * log H(x) / x`

Concrete comparisons at integer and non-integer points, and a lower bound from the value
at `4`, exercise `MetaMathlibExt.exp_harmonicExtension_mul_log_div_monotoneOn`.
-/

namespace MathlibExtTest.NumberTheory.RobinKanekoLagariasExpHarmonicExtensionMulLogDivMonotoneOn

open Real

example : exp (MetaMathlibExt.harmonicExtension 4) * log (MetaMathlibExt.harmonicExtension 4) / 4 ≤
    exp (MetaMathlibExt.harmonicExtension 5) * log (MetaMathlibExt.harmonicExtension 5) / 5 :=
  MetaMathlibExt.exp_harmonicExtension_mul_log_div_monotoneOn (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr (by norm_num)) (by norm_num)

example : exp (MetaMathlibExt.harmonicExtension 4) * log (MetaMathlibExt.harmonicExtension 4) / 4 ≤
    exp (MetaMathlibExt.harmonicExtension (9 / 2)) * log (MetaMathlibExt.harmonicExtension (9 / 2)) /
      (9 / 2) :=
  MetaMathlibExt.exp_harmonicExtension_mul_log_div_monotoneOn (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr (by norm_num)) (by norm_num)

example (y : ℝ) (hy : 5 ≤ y) :
    exp (25 / 12) * log (25 / 12) / 4 ≤
    exp (MetaMathlibExt.harmonicExtension y) * log (MetaMathlibExt.harmonicExtension y) / y := by
  have h4H : ((harmonic 4 : ℚ) : ℝ) = 25 / 12 := by norm_num [harmonic, Finset.sum_range_succ]
  have h4 : MetaMathlibExt.harmonicExtension 4 = 25 / 12 := by
    have h := MetaMathlibExt.harmonicExtension_natCast 4
    simpa only [h4H, Nat.cast_ofNat] using h
  rw [← h4]
  exact MetaMathlibExt.exp_harmonicExtension_mul_log_div_monotoneOn (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr ((by norm_num : (4 : ℝ) ≤ 5).trans hy))
    ((by norm_num : (4 : ℝ) ≤ 5).trans hy)

end MathlibExtTest.NumberTheory.RobinKanekoLagariasExpHarmonicExtensionMulLogDivMonotoneOn
