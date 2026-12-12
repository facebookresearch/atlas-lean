/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.NorlundSeriesTsumNatMulCatalanMulHarmonicSpecial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-!
# Consequences of the n-weighted Catalan–harmonic evaluations

The Catalan–harmonic series exceeds two. Combining the two series eliminates the square
of pi and yields a relation involving the logarithm of two.

Source: Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18, Theorem 7, particular cases and identity (16).
-/

namespace MathlibExtTest.Analysis.NorlundSeriesTsumNatMulCatalanMulHarmonicSpecial

/-- The n-weighted Catalan–harmonic sum is strictly greater than two. -/
public theorem catalan_harmonic_series_gt_two :
    2 < ∑' n : ℕ, (n : ℝ) * catalan n / 4 ^ n * (harmonic (n + 1) : ℝ) / ((n : ℝ) + 1) := by
  rw [MetaMathlibExt.tsum_nat_mul_catalan_mul_harmonic_special.1]
  nlinarith [Real.pi_gt_three]

/-- The two weighted harmonic sums satisfy a relation in which the pi terms cancel. -/
public theorem weighted_harmonic_series_relation :
    (∑' n : ℕ, (n : ℝ) * catalan n / 4 ^ n * (harmonic (n + 1) : ℝ) / ((n : ℝ) + 1)) +
      4 * (∑' n : ℕ, (n : ℝ) * (∑ j ∈ Finset.range (n + 2), 1 / (2 * (j : ℝ) + 1)) /
        (((n : ℝ) + 1) * (2 * n + 1) * (2 * n + 3))) = 9 - 8 * Real.log 2 := by
  rw [MetaMathlibExt.tsum_nat_mul_catalan_mul_harmonic_special.1,
    MetaMathlibExt.tsum_nat_mul_catalan_mul_harmonic_special.2]
  linarith

end MathlibExtTest.Analysis.NorlundSeriesTsumNatMulCatalanMulHarmonicSpecial
