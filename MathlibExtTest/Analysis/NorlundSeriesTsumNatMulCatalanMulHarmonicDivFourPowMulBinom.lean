/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.NorlundSeriesTsumNatMulCatalanMulHarmonicDivFourPowMulBinom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A specialization of the Catalan–harmonic evaluation

At `z = 2`, the digamma factor reduces to a logarithm while the reciprocal-square series
retains its coefficient.

Source: Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18, Theorem 7, identity (15)
(`integers-2025-A18-thm-7`).
-/

namespace MathlibExtTest.Analysis.NorlundSeriesTsumNatMulCatalanMulHarmonicDivFourPowMulBinom

/-- The specialization at `z = 2`, with the digamma factor evaluated explicitly. -/
public theorem specialization_two :
    ∑' n : ℕ, (n : ℂ) * catalan n *
        (Complex.digamma (n + 2 + 1) + Real.eulerMascheroniConstant) /
        (4 ^ n * ∏ j ∈ Finset.Icc 1 n, (2 + j : ℂ) / j) =
      8 * Complex.log 2 - 16 / 3 +
        2 * ∑' j : ℕ, (1 / ((j : ℂ) + 2 + 1 / 2) ^ 2 +
          1 / ((j : ℂ) + 2 - 1 / 2) ^ 2 - 2 / ((j : ℂ) + 2) ^ 2) := by
  have hp (w : ℂ) (hw : 0 < w.re) (m : ℕ) : w ≠ -(m : ℂ) := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 : Complex.digamma 2 = 1 - Real.eulerMascheroniConstant := by
    have h := Complex.digamma_nat_add_one 1
    norm_num [harmonic] at h
    exact h
  have h3 : Complex.digamma 3 = 3 / 2 - Real.eulerMascheroniConstant := by
    have h := Complex.digamma_nat_add_one 2
    norm_num [harmonic] at h
    exact h
  have hhalf : Complex.digamma (3 / 2) =
      2 - 2 * Complex.log 2 - Real.eulerMascheroniConstant := by
    rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num,
      Complex.digamma_apply_add_one _ (hp (1 / 2) (by norm_num)), Complex.digamma_one_half]
    ring
  have hhalf' : Complex.digamma (5 / 2) =
      8 / 3 - 2 * Complex.log 2 - Real.eulerMascheroniConstant := by
    rw [show (5 / 2 : ℂ) = 3 / 2 + 1 by norm_num,
      Complex.digamma_apply_add_one _ (hp (3 / 2) (by norm_num)), hhalf]
    ring
  have h := MetaMathlibExt.tsum_nat_mul_catalan_mul_harmonic_div_four_pow_mul_binom
    (z := 2) (by norm_num)
  rw [h, show (2 + 1 : ℂ) = 3 by norm_num, show (2 + 1 / 2 : ℂ) = 5 / 2 by norm_num,
    show (2 - 1 / 2 : ℂ) = 3 / 2 by norm_num, h2, h3, hhalf, hhalf']
  ring

end MathlibExtTest.Analysis.NorlundSeriesTsumNatMulCatalanMulHarmonicDivFourPowMulBinom
