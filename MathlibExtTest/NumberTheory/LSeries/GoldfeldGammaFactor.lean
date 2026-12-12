/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.LSeries.GoldfeldGammaFactor

/-!
# Tests for the archimedean factors of Goldfeld's condition (C3)
-/

@[expose] public section

namespace MathlibExtTest.NumberTheory.LSeries.GoldfeldGammaFactor

/-- For the level `N = 37` and `d = 7`, at `s = 1`. -/
example : (7 : ℂ) ^ (1 : ℂ) * (((37 / (4 * Real.pi ^ 2) : ℝ) : ℂ) ^ (1 : ℂ) * Complex.Gamma 1 ^ 2) =
    ((37 : ℂ) ^ ((1 : ℂ) / 2) * (2 * Real.pi : ℂ) ^ (-(1 : ℂ)) * Complex.Gamma 1) *
      (((37 * 7 ^ 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) * (2 * Real.pi : ℂ) ^ (-(1 : ℂ)) *
        Complex.Gamma 1) := by
  exact_mod_cast MetaMathlibExt.goldfeld_gammaFactor_eq 37 7 (by norm_num) (by norm_num) 1

end MathlibExtTest.NumberTheory.LSeries.GoldfeldGammaFactor
