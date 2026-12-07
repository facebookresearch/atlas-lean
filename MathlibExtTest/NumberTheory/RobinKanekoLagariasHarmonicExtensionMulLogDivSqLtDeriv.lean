/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinKanekoLagariasHarmonicExtensionMulLogDivSqLtDeriv

namespace MathlibExtTest.NumberTheory.RobinKanekoLagariasHarmonicExtensionMulLogDivSqLtDeriv

open MetaMathlibExt Real

-- At the endpoint the harmonic extension is H₄ = 25/12, giving a concrete
-- lower bound for the derivative there.
example : (25 / 12 : ℝ) * log (25 / 12) / 4 ^ 2 < deriv harmonicExtension 4 := by
  have h₄ : harmonicExtension 4 = 25 / 12 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, harmonicExtension_natCast]
    norm_num [harmonic_succ]
  have h := harmonicExtension_mul_log_div_sq_lt_deriv 4 le_rfl
  have hLHS : harmonicExtension 4 * log (harmonicExtension 4) / 4 ^ 2
      = (25 / 12 : ℝ) * log (25 / 12) / 4 ^ 2 := by rw [h₄]
  rwa [hLHS] at h

-- Exercise the theorem at a non-boundary integer input.
example : harmonicExtension 5 * log (harmonicExtension 5) / 5 ^ 2 <
    deriv harmonicExtension 5 :=
  harmonicExtension_mul_log_div_sq_lt_deriv 5 (by norm_num)

-- Exercise the theorem at a nonintegral input.
example : harmonicExtension (9 / 2) * log (harmonicExtension (9 / 2)) / (9 / 2) ^ 2 <
    deriv harmonicExtension (9 / 2) :=
  harmonicExtension_mul_log_div_sq_lt_deriv (9 / 2) (by norm_num)

end MathlibExtTest.NumberTheory.RobinKanekoLagariasHarmonicExtensionMulLogDivSqLtDeriv
