/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.NorlundSeriesTsumOddMulCatalanMulHarmonicSpecial

/-!
# Corollaries of the odd-weighted Catalan–harmonic special values

Normalize the first series by π², subtract the two ordinary harmonic series,
and cancel π² between the first and odd harmonic series.

Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18 (primary text: arXiv:2410.22343),
Theorem 6, particular cases and identity (14).
-/

namespace MathlibExtTest.Analysis.NorlundSeriesTsumOddMulCatalanMulHarmonicSpecial

open MetaMathlibExt

example :
    (∑' n : ℕ, (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * catalan n *
      (harmonic (n + 1) : ℝ) / 4 ^ n) / Real.pi ^ 2 = 2 / 3 := by
  rw [tsum_odd_mul_catalan_mul_harmonic_special.1]
  field_simp [Real.pi_ne_zero]

example :
    (∑' n : ℕ, (2 * (n : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 1)) * catalan n *
      (harmonic (n + 2) : ℝ) / 4 ^ n) -
    (∑' n : ℕ, (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * catalan n *
      (harmonic (n + 1) : ℝ) / 4 ^ n) = 4 * Real.log 2 - 8 := by
  rw [tsum_odd_mul_catalan_mul_harmonic_special.2.1,
    tsum_odd_mul_catalan_mul_harmonic_special.1]
  ring

example :
    (∑' n : ℕ, (∑ j ∈ Finset.range (n + 2), 1 / (2 * (j : ℝ) + 1)) /
      (((n : ℝ) + 1) * (2 * n + 3))) +
    (∑' n : ℕ, (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * catalan n *
      (harmonic (n + 1) : ℝ) / 4 ^ n) / 4 = 4 - 2 * Real.log 2 := by
  rw [tsum_odd_mul_catalan_mul_harmonic_special.2.2,
    tsum_odd_mul_catalan_mul_harmonic_special.1]
  ring

end MathlibExtTest.Analysis.NorlundSeriesTsumOddMulCatalanMulHarmonicSpecial
