/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.VanDerWaerdenSumProductClassification

open MetaMathlibExt

-- The largest vanishing modulus supplies two consecutive blocks even on the constant unit word.
example : ∃ l : ℕ, 1 < l ∧ 8 ∣ l + 1 := by
  have h := (sumAddMulProd_one_classification (n := 8) (hn := by decide)).2.1 (by decide)
  obtain ⟨l, hl, s, hs⟩ := h 2 (by decide) (fun _ => 1)
  refine ⟨l, hl, (ZMod.natCast_eq_zero_iff (l + 1) 8).mp ?_⟩
  simpa [sumAddMulProdFamily] using hs 1 (by decide)

-- Modulus six attains the exact threshold between one and two blocks.
example : IsMVanishingFamily 1 (sumAddMulProdFamily (1 : ZMod 6)) ∧
    ¬ IsMVanishingFamily 2 (sumAddMulProdFamily (1 : ZMod 6)) := by
  obtain ⟨h₁, h₂⟩ := (sumAddMulProd_one_classification (n := 6) (hn := by decide)).2.2 rfl
  exact ⟨h₁, h₂ 2 (by decide)⟩

-- A prime modulus above seven and a mixed prime power multiple both fail at one block.
example : ¬ IsMVanishingFamily 1 (sumAddMulProdFamily (1 : ZMod 11)) :=
  (sumAddMulProd_one_classification (hn := by decide)).1 (by decide) 1 (by decide)

example : ¬ IsMVanishingFamily 1 (sumAddMulProdFamily (1 : ZMod 24)) :=
  (sumAddMulProd_one_classification (hn := by decide)).1 (by decide) 1 (by decide)

-- The obstruction for the negative sign already occurs at the two-block threshold.
example : ¬ IsMVanishingFamily 2 (sumAddMulProdFamily (-1 : ZMod 6)) :=
  (not_isMVanishingFamily_sumAddMulProd_six (m := 2) (by decide)).1

-- Both signs are ruled out for a larger number of blocks as well.
example : ¬ IsMVanishingFamily 3 (sumAddMulProdFamily (-1 : ZMod 6)) ∧
    ¬ IsMVanishingFamily 3 (sumAddMulProdFamily (1 : ZMod 6)) :=
  not_isMVanishingFamily_sumAddMulProd_six (by decide)

-- On the constant unit word modulo 9, the two-block conclusion forces `l ≡ 1`.
example : ∃ l : ℕ, 1 < l ∧ l ≡ 1 [MOD 9] := by
  have h := isVanishingFamily_sumAddMulProd_neg_one_prime_pow (p := 3) (k := 2)
    (by decide) (by decide)
  obtain ⟨l, hl, _, hs⟩ := h 2 (by decide) (fun _ => (1 : ZMod 9))
  have hsum : (l : ZMod 9) - 1 = 0 := by
    simpa [sumAddMulProdFamily, nsmul_eq_mul, sub_eq_add_neg] using hs 1 (by decide)
  refine ⟨l, hl, (ZMod.natCast_eq_natCast_iff l 1 9).mp ?_⟩
  simpa using sub_eq_zero.mp hsum

-- On the constant nonunit word, the product is zero and the sum forces `9 ∣ 3 * l`.
example : ∃ l : ℕ, 1 < l ∧ 9 ∣ 3 * l := by
  have h := isVanishingFamily_sumAddMulProd_neg_one_prime_pow (p := 3) (k := 2)
    (by decide) (by decide)
  obtain ⟨l, hl, _, hs⟩ := h 2 (by decide) (fun _ => (3 : ZMod 9))
  have hpow : (3 : ZMod 9) ^ l = 0 := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ l from hl)
    rw [pow_add, show (3 : ZMod 9) ^ 2 = 0 by decide, zero_mul]
  refine ⟨l, hl, (ZMod.natCast_eq_zero_iff (3 * l) 9).mp ?_⟩
  simpa [sumAddMulProdFamily, nsmul_eq_mul, hpow, mul_comm] using hs 1 (by decide)
