/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.NumberTheory.AKSOrder

/-! Independent order certificates and a client of the AKS modulus bound. -/

namespace Cslib.Algorithms.Lean.AKS

open Real
open MathlibExt.NumberTheory.GaussPrimitiveRoots (mulOrdMod mulOrdMod_eq_orderOf_natCast)

-- At `n = 2`, the ceiling alone is 1. The witness 3 uses the `max` fallback;
-- the nontrivial residue 2 squares to 1 modulo 3.
example : 1 ≤ (3 : ℕ) ∧ 3 ≤ max 3 ⌈logb 2 (2 : ℝ) ^ 5⌉₊ ∧ (2 : ℕ).Coprime 3 ∧
    logb 2 (2 : ℝ) ^ 2 < (mulOrdMod 3 2 : ℝ) := by
  have hc : (2 : ℕ).Coprime 3 := by decide
  have ho : mulOrdMod 3 2 = 2 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [mulOrdMod_eq_orderOf_natCast hc, orderOf_eq_prime_iff]
    exact ⟨by decide, by decide⟩
  refine ⟨by decide, le_max_left .., hc, ?_⟩
  norm_num [ho, logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]

-- A non-power of two: modulo 7, the powers of 3 up through the first return to 1
-- are 3, 2, 6, 4, 5, 1. Also `3/2 ≤ log₂ 3 < 2`, using `8 ≤ 9` and `3 < 4`.
example : 1 ≤ (7 : ℕ) ∧ 7 ≤ max 3 ⌈logb 2 (3 : ℝ) ^ 5⌉₊ ∧ (3 : ℕ).Coprime 7 ∧
    logb 2 (3 : ℝ) ^ 2 < (mulOrdMod 7 3 : ℝ) := by
  have hc : (3 : ℕ).Coprime 7 := by decide
  have ho : mulOrdMod 7 3 = 6 := by
    rw [mulOrdMod_eq_orderOf_natCast hc, orderOf_eq_iff (by decide : 0 < (6 : ℕ))]
    refine ⟨by decide, fun m hm hm₀ => ?_⟩
    interval_cases m <;> decide
  have hlo : (3 : ℝ) / 2 ≤ logb 2 3 := by
    have h : logb 2 ((2 : ℝ) ^ (3 : ℕ)) ≤ logb 2 ((3 : ℝ) ^ (2 : ℕ)) :=
      logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
    norm_num at h
    linarith
  have hhi : logb 2 3 < 2 := by
    calc
      logb 2 3 < logb 2 ((2 : ℝ) ^ (2 : ℕ)) :=
        logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
      _ = 2 := by rw [logb_pow, logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; norm_num
  refine ⟨by decide, le_max_of_le_right ?_, hc, ?_⟩
  · have h : ((3 : ℝ) / 2) ^ 5 ≤ logb 2 3 ^ 5 := by gcongr
    exact_mod_cast (show (7 : ℝ) ≤ (⌈logb 2 3 ^ 5⌉₊ : ℝ) from
      (by norm_num : (7 : ℝ) ≤ (3 / 2) ^ 5).trans (h.trans (Nat.le_ceil _)))
  · have h : logb 2 3 ^ 2 ≤ (2 : ℝ) ^ 2 := by gcongr
    rw [ho]
    norm_num at h ⊢
    linarith

-- Modulus 17 is small enough and coprime to 4, but 4² is -1, so 4⁴ is the
-- first return to 1. Thus this modulus meets the threshold exactly and is rejected.
example : (17 : ℕ) ≤ max 3 ⌈logb 2 (4 : ℝ) ^ 5⌉₊ ∧ (4 : ℕ).Coprime 17 ∧
    logb 2 (4 : ℝ) ^ 2 = (mulOrdMod 17 4 : ℝ) := by
  have hc : (4 : ℕ).Coprime 17 := by decide
  have ho : mulOrdMod 17 4 = 4 := by
    rw [mulOrdMod_eq_orderOf_natCast hc, orderOf_eq_iff (by decide : 0 < (4 : ℕ))]
    refine ⟨by decide, fun m hm hm₀ => ?_⟩
    interval_cases m <;> decide
  have hlog : logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, logb_pow,
      logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  refine ⟨le_max_of_le_right ?_, hc, ?_⟩
  · have h : (17 : ℝ) ≤ (⌈logb 2 (4 : ℝ) ^ 5⌉₊ : ℝ) := by
      rw [hlog]
      exact (by norm_num : (17 : ℝ) ≤ 2 ^ 5).trans (Nat.le_ceil _)
    exact_mod_cast h
  · norm_num [hlog, ho]

-- At the start of the general proof's range, the nonidentity residue 8 has
-- prime order 11 modulo 23: its eleventh power reduces to 1.
example : 1 ≤ (23 : ℕ) ∧ 23 ≤ max 3 ⌈logb 2 (8 : ℝ) ^ 5⌉₊ ∧ (8 : ℕ).Coprime 23 ∧
    logb 2 (8 : ℝ) ^ 2 < (mulOrdMod 23 8 : ℝ) := by
  have hc : (8 : ℕ).Coprime 23 := by decide
  have ho : mulOrdMod 23 8 = 11 := by
    let : Fact (Nat.Prime 11) := ⟨by decide⟩
    rw [mulOrdMod_eq_orderOf_natCast hc, orderOf_eq_prime_iff]
    exact ⟨by decide, by decide⟩
  have hlog : logb 2 (8 : ℝ) = 3 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, logb_pow,
      logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  refine ⟨by decide, le_max_of_le_right ?_, hc, by norm_num [hlog, ho]⟩
  have h : (23 : ℝ) ≤ (⌈logb 2 (8 : ℝ) ^ 5⌉₊ : ℝ) := by
    rw [hlog]
    exact (by norm_num : (23 : ℝ) ≤ 3 ^ 5).trans (Nat.le_ceil _)
  exact_mod_cast h

-- A client at a composite input, checking the exact public bound and strict inequality.
example : ∃ r : ℕ, 1 ≤ r ∧ r ≤ max 3 ⌈logb 2 (12 : ℝ) ^ 5⌉₊ ∧ (12 : ℕ).Coprime r ∧
    logb 2 (12 : ℝ) ^ 2 < (mulOrdMod r 12 : ℝ) :=
  exists_small_modulus_large_order 12 (by decide)

-- The existence theorem applies at the smallest allowed input.
example : ∃ r : ℕ, 1 ≤ r ∧ r ≤ max 3 ⌈logb 2 (2 : ℝ) ^ 5⌉₊ ∧ (2 : ℕ).Coprime r ∧
    logb 2 (2 : ℝ) ^ 2 < (mulOrdMod r 2 : ℝ) :=
  exists_small_modulus_large_order 2 (by decide)

-- Modulo 0, the residue of 1 is the multiplicative identity.
example : mulOrdMod 0 1 = 1 := by
  rw [mulOrdMod_eq_orderOf_natCast (by decide : (1 : ℕ).Coprime 0), Nat.cast_one, orderOf_one]

-- Modulo 1, the residue of 0 is also the multiplicative identity.
example : mulOrdMod 1 0 = 1 := by
  rw [mulOrdMod_eq_orderOf_natCast (by decide : (0 : ℕ).Coprime 1), Nat.cast_zero,
    Subsingleton.elim (0 : ZMod 1) 1, orderOf_one]

end Cslib.Algorithms.Lean.AKS
