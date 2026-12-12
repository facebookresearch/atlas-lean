/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionLimsupZeckendorfBinaryCountDivRpow

/-!
# Tests for the limsup of the binary count without adjacent ones

The limsup theorem implies that the count exceeds the normalizing power at arbitrarily large
positive real bounds.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Theorem 1, Equation (1) (arXiv:2308.12872v1, Section 1).
-/

namespace MathlibExtTest.NumberTheory.Digits
namespace ZeckendorfBinaryExpansionLimsupZeckendorfBinaryCountDivRpow

example : ∃ᶠ x : ℝ in Filter.atTop,
    x ^ Real.logb 2 Real.goldenRatio <
      ({n : ℕ | (n : ℝ) < x ∧ n &&& (n >>> 1) = 0}.ncard : ℝ) := by
  let γ := Real.logb 2 Real.goldenRatio
  let f := fun x : ℝ =>
    ({n : ℕ | (n : ℝ) < x ∧ n &&& (n >>> 1) = 0}.ncard : ℝ) / x ^ γ
  have hγ : 0 < γ := Real.logb_pos (by norm_num) Real.one_lt_goldenRatio
  have hthree : Real.goldenRatio < (3 : ℝ) ^ γ := by
    rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      Real.goldenRatio_pos]
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num) hγ
  have hphi : (4 / 3 : ℝ) < Real.goldenRatio := by
    have hs : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    rw [Real.goldenRatio]
    linarith
  have hconstant : 1 < (3 : ℝ) ^ γ * (Real.goldenRatio + 2) / 5 := by
    have hh := mul_lt_mul_of_pos_right hthree (by linarith [Real.goldenRatio_pos] :
      0 < Real.goldenRatio + 2)
    rw [lt_div_iff₀ (by norm_num)]
    nlinarith [Real.goldenRatio_sq]
  have hcb : Filter.atTop.IsCoboundedUnder (· ≤ ·) f :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun x hx =>
        div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le γ))
  have hlim : Filter.limsup f Filter.atTop =
      (3 : ℝ) ^ γ * (Real.goldenRatio + 2) / 5 :=
    MetaMathlibExt.limsup_zeckendorfBinaryCount_div_rpow
  have hf := Filter.frequently_lt_of_lt_limsup hcb (hlim.symm ▸ hconstant)
  apply (hf.and_eventually (Filter.eventually_gt_atTop (0 : ℝ))).mono
  intro x hx
  simpa only [one_mul] using (lt_div_iff₀ (Real.rpow_pos_of_pos hx.2 γ)).mp hx.1

end ZeckendorfBinaryExpansionLimsupZeckendorfBinaryCountDivRpow
end MathlibExtTest.NumberTheory.Digits
