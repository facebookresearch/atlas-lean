/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.BinomidIndexPeriodicOfMonotone
import MathlibExt.NumberTheory.BinomidPrimeDivisibility
import MathlibExt.NumberTheory.LexMinimalExtensionMonoid

open MetaMathlibExt

/-- The increasing index `0, 1, 2, …` gives infinitely many even inner-coefficient rows. -/
example : {n : ℕ | ∀ k, 1 ≤ k → k < n → ∃ z : ℤ,
    generalizedBinomialCoefficient (fun i => 2 ^ (i - 1)) k (n - k) = (2 : ℚ) * z}.Infinite := by
  have hsuper (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
      (∑ i ∈ Finset.range a, i) + (∑ i ∈ Finset.range b, i) < ∑ i ∈ Finset.range (a + b), i := by
    rw [Finset.sum_range_add (fun i => i), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    have hpos : 0 < b * a := Nat.mul_pos hb ha
    omega
  apply infinite_setOf_prime_dvd_nomid_of_not_isLexMinimalExtension (μ := id)
    (isBinomidIndex_of_monotone fun _ _ h => h) _ (by decide)
  intro hlex
  obtain ⟨m, hm, hmin⟩ := isLexMinimalExtension_iff_exists_pos.mp hlex
  have h := (isLexMinimalExtensionOf_iff_forall_lt hm
    (fun a b ha hb _ => (hsuper a b ha hb).le)).mp hmin (m + 1) (by omega)
  obtain ⟨a, b, ha, hb, hab, heq⟩ := h.2
  exact (hsuper a b ha hb).ne (hab ▸ heq)

-- The nonconstant periodic index 1, 2, 1, 2 has factorials 2, 8, 16, 64 at p = 2.
local notation "η" => fun i : ℕ => i % 2 + 1
local notation "f" => fun i : ℕ => 2 ^ (η (i - 1))

-- At row 4 the middle coefficient is 1, while the first inner coefficient is 2.
example : generalizedBinomialCoefficient f 2 2 = 1 ∧
    generalizedBinomialCoefficient f 1 3 = 2 := by
  have h₁ : generalizedFactorial f 1 = 2 := by
    norm_num [generalizedFactorial_eq_prod_range, Finset.prod_range_succ]
  have h₂ : generalizedFactorial f 2 = 8 := by
    norm_num [generalizedFactorial_eq_prod_range, Finset.prod_range_succ]
  have h₃ : generalizedFactorial f 3 = 16 := by
    norm_num [generalizedFactorial_eq_prod_range, Finset.prod_range_succ]
  have h₄ : generalizedFactorial f 4 = 64 := by
    norm_num [generalizedFactorial_eq_prod_range, Finset.prod_range_succ]
  constructor
  · apply (generalizedBinomialCoefficient_eq_iff_of_ne_zero 2 2 (by simp [h₂]) (by simp [h₂])).mpr
    norm_num [show 2 + 2 = 4 by decide, h₄, h₂]
  · apply (generalizedBinomialCoefficient_eq_iff_of_ne_zero 1 3 (by simp [h₁]) (by simp [h₃])).mpr
    norm_num [show 1 + 3 = 4 by decide, h₄, h₁, h₃]

example : ∃ k, 1 ≤ k ∧ k < 4 ∧ generalizedBinomialCoefficient f k (4 - k) = 1 := by
  have hmono : MonotoneOn (fun i : ℕ => i + 1) (Set.Iio 2) :=
    fun _ _ _ _ hab => Nat.add_le_add_right hab 1
  have hlex : IsLexMinimalExtensionOf η 2 :=
    isLexMinimalExtensionOf_periodic_of_monotoneOn (by decide) hmono
  exact hlex.exists_nomid_eq_one (by decide) (by decide : Nat.Prime 2) (by decide)
