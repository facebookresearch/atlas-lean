/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.NorlundSeriesTsumOddMulCatalanMulHarmonicDivFourPowMulBinom
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.HalfIntegerHarmonic

/-!
# The odd-weighted Catalan harmonic series at two

Specializing at `z = 2` gives a series in ordinary harmonic numbers with value
`8 * Complex.log 2 + 8 * riemannZeta 2 - 16`.

## References

* Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
  Nörlund*, INTEGERS 25 (2025), Article A18; arXiv:2410.22343, Theorem 7, identity (33).
-/

namespace MathlibExtTest.Analysis.NorlundSeriesTsumOddMulCatalanMulHarmonicDivFourPowMulBinom

open MetaMathlibExt

example :
    ∑' n : ℕ, 2 * (2 * (n : ℂ) + 1) * catalan n * (harmonic (n + 2) : ℂ) /
        (4 ^ n * (n + 1) * (n + 2)) =
      8 * Complex.log 2 + 8 * riemannZeta 2 - 16 := by
  have hprod (n : ℕ) : (∏ j ∈ Finset.Icc 1 n, (2 + j : ℂ) / j) =
      ((n + 1) * (n + 2)) / 2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Nat.cast_succ]
      have hne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp [hne]
      ring
  have hs (w : ℂ) : Summable (fun j : ℕ ↦ 1 / ((j : ℂ) + w) ^ 2) := by
    have h := (Complex.summable_norm_one_div_add_nat_succ_sq (w - 1)).of_norm
    convert h using 1
    funext j
    congr 2
    push_cast
    ring
  have hhalf := (harmonic_nat_sub_half_values 1).2.1
  simp only [Nat.cast_one, Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add,
    one_pow, div_one, mul_one] at hhalf
  have hdenhalf (j : ℕ) : (j : ℂ) + 1 + 1 / 2 = j + 3 / 2 := by ring
  simp_rw [hdenhalf] at hhalf
  have htail := (hs 1).tsum_eq_zero_add
  simp only [Nat.cast_zero, zero_add, one_pow, div_one] at htail
  have hsq :
      ∑' j : ℕ, (1 / ((j : ℂ) + 2 - 1 / 2) ^ 2 - 1 / ((j : ℂ) + 2) ^ 2) =
        2 * riemannZeta 2 - 3 := by
    have hleft : Summable (fun j : ℕ ↦ 1 / ((j : ℂ) + 2 - 1 / 2) ^ 2) :=
      (hs (3 / 2)).congr (fun j ↦ by congr 2; ring)
    rw [hleft.tsum_sub (hs 2)]
    rw [(hs 1).tsum_sub (hs (3 / 2))] at hhalf
    have hdennat (j : ℕ) : ((j + 1 : ℕ) : ℂ) + 1 = j + 2 := by push_cast; ring
    simp_rw [hdennat] at htail
    have hden : (fun j : ℕ ↦ 1 / ((j : ℂ) + 2 - 1 / 2) ^ 2) =
        (fun j : ℕ ↦ 1 / ((j : ℂ) + 3 / 2) ^ 2) := by
      funext j
      congr 2
      ring
    rw [hden]
    linear_combination -hhalf + htail
  have h := tsum_odd_mul_catalan_mul_harmonic_div_four_pow_mul_binom
    (z := 2) (by norm_num)
  have hnat (n : ℕ) : Complex.digamma (n + (2 : ℂ) + 1) +
      Real.eulerMascheroniConstant = (harmonic (n + 2) : ℂ) := by
    have h := Complex.digamma_nat_add_one (n + 2)
    push_cast at h
    linear_combination h
  have htwo := Complex.digamma_nat_add_one 1
  have hthree := Complex.digamma_nat_add_one 2
  have hthreehalf := (harmonic_nat_sub_half_values 1).1
  norm_num [harmonic, Finset.sum_range_succ] at htwo hthree hthreehalf
  rw [hsq] at h
  simp_rw [hprod, hnat] at h
  convert h using 1
  · apply tsum_congr
    intro n
    rw [← mul_div_assoc, div_div_eq_mul_div]
    ring
  · rw [show (2 + 1 : ℂ) = 3 by norm_num, show (2 - 1 / 2 : ℂ) = 3 / 2 by norm_num,
      hthree, htwo]
    have heq : Complex.digamma (3 / 2) =
        2 - 2 * Complex.log 2 - Real.eulerMascheroniConstant := by
      linear_combination hthreehalf
    rw [heq]
    ring

end MathlibExtTest.Analysis.NorlundSeriesTsumOddMulCatalanMulHarmonicDivFourPowMulBinom
