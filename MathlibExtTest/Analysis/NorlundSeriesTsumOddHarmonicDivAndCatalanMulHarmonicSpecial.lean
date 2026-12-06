/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.NorlundSeriesTsumOddHarmonicDivAndCatalanMulHarmonicSpecial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the odd harmonic and Catalan–harmonic series

Removing the initial summand gives both tail evaluations. The positivity and upper bound
of pi ensure summability before the initial summand is removed.

## References

Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18 (primary text: arXiv:2410.22343),
Theorem 4, identities (8) and (9).
-/

namespace MathlibExtTest.Analysis.NorlundSeriesTsumOddHarmonicDivAndCatalanMulHarmonicSpecial

example :
    ∑' n : ℕ, (∑ j ∈ Finset.range (n + 2), 1 / (2 * (j : ℝ) + 1)) /
      (((n : ℝ) + 2) * (2 * n + 3)) = Real.pi ^ 2 / 6 - 1 := by
  let f (n : ℕ) : ℝ := (∑ j ∈ Finset.range (n + 1), 1 / (2 * (j : ℝ) + 1)) /
    (((n : ℝ) + 1) * (2 * n + 1))
  have h : ∑' n, f n = Real.pi ^ 2 / 6 :=
    MetaMathlibExt.tsum_odd_harmonic_div_and_catalan_mul_harmonic_special.1
  have hs : Summable f := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at h
    nlinarith [Real.pi_pos]
  rw [hs.tsum_eq_zero_add] at h
  have h0 : f 0 = 1 := by norm_num [f]
  rw [h0] at h
  have ht : ∑' n, f (n + 1) = Real.pi ^ 2 / 6 - 1 := by linarith
  convert ht using 1
  apply tsum_congr
  intro n
  dsimp [f]
  push_cast
  congr 1
  ring

example :
    ∑' n : ℕ, (catalan (n + 1) : ℝ) / 4 ^ (n + 1) * (harmonic (n + 2) : ℝ) /
      ((n : ℝ) + 2) = 7 - 2 * Real.pi ^ 2 / 3 := by
  let f (n : ℕ) : ℝ := (catalan n : ℝ) / 4 ^ n * (harmonic (n + 1) : ℝ) / ((n : ℝ) + 1)
  have h : ∑' n, f n = 8 - 2 * Real.pi ^ 2 / 3 :=
    MetaMathlibExt.tsum_odd_harmonic_div_and_catalan_mul_harmonic_special.2
  have hs : Summable f := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at h
    nlinarith [Real.pi_pos, Real.pi_lt_d2]
  rw [hs.tsum_eq_zero_add] at h
  have h0 : f 0 = 1 := by norm_num [f, harmonic]
  rw [h0] at h
  have ht : ∑' n, f (n + 1) = 7 - 2 * Real.pi ^ 2 / 3 := by linarith
  convert ht using 1
  apply tsum_congr
  intro n
  dsimp [f]
  push_cast
  congr 1
  ring

end MathlibExtTest.Analysis.NorlundSeriesTsumOddHarmonicDivAndCatalanMulHarmonicSpecial
