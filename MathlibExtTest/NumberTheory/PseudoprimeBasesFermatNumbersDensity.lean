/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FermatNumbersModPrime
import MathlibExt.NumberTheory.PseudoprimeBasesFermatNumbersDensity

open Filter MetaMathlibExt Set

private abbrev exceptional : Set ℕ := {n : ℕ | 1 < n ∧ ¬n.Prime ∧ Odd n ∧
  ¬∃ H : Subgroup (ZMod n)ˣ, ∀ u : (ZMod n)ˣ, u ∈ H ↔ IsStrongPseudoprime n (u : ZMod n)}

-- The theorem bounds the proportion below a cutoff, in the ambient set of all naturals.
example : ∀ᶠ N : ℕ in atTop, ((exceptional ∩ Iio N).ncard : ℝ) / N < 1 / 100 :=
  (Set.hasDensity_nat_iff.mp
    hasDensity_zero_strongPseudoprime_bases_not_subgroup).eventually_lt_const (by norm_num)

-- Wagstaff's Example 2: bases 21 and 174 pass, but their product 118 does not.
private theorem exceptional_221 : 221 ∈ exceptional := by
  have hn : 1 < (221 : ℕ) := by decide
  have hc : ¬Nat.Prime 221 := Nat.not_prime_mul (a := 13) (b := 17) (by decide) (by decide)
  have ho : Odd (221 : ℕ) := by decide
  refine ⟨hn, hc, ho, ?_⟩
  rintro ⟨H, hH⟩
  let a : (ZMod 221)ˣ := ZMod.unitOfCoprime 21 (by decide)
  let b : (ZMod 221)ˣ := ZMod.unitOfCoprime 174 (by decide)
  have ha : IsStrongPseudoprime 221 (a : ZMod 221) :=
    isStrongPseudoprime_iff.mpr ⟨hn, hc, ho, 2, 55, rfl, by decide,
      Or.inr ⟨1, by decide, by decide⟩⟩
  have hb : IsStrongPseudoprime 221 (b : ZMod 221) :=
    isStrongPseudoprime_iff.mpr ⟨hn, hc, ho, 2, 55, rfl, by decide,
      Or.inr ⟨1, by decide, by decide⟩⟩
  have hab := H.mul_mem ((hH a).mpr ha) ((hH b).mpr hb)
  obtain ⟨_, _, _, k, d, hkd, hd, hpow⟩ := isStrongPseudoprime_iff.mp ((hH (a * b)).mp hab)
  have hsplit : 2 ^ k * d = 2 ^ (2 : ℕ) * 55 := hkd.symm
  obtain ⟨hk', hd'⟩ := (Nat.two_pow_mul_odd_inj hd (by decide)).mp hsplit
  subst k
  subst d
  rcases hpow with h | ⟨i, hi, h⟩
  · exact (by decide : ¬((↑(a * b) : ZMod 221) ^ 55 = 1)) h
  · interval_cases i
    · exact (by decide : ¬((↑(a * b) : ZMod 221) ^ (2 ^ 0 * 55) = -1)) h
    · exact (by decide : ¬((↑(a * b) : ZMod 221) ^ (2 ^ 1 * 55) = -1)) h

private abbrev criteriaFail : Set ℕ := {n : ℕ | 1 < n ∧ ¬n.Prime ∧ Odd n ∧
  ¬((∃ H : Subgroup (ZMod n)ˣ, ∀ u : (ZMod n)ˣ, u ∈ H ↔ IsStrongPseudoprime n (u : ZMod n)) ∧
    {b : ℕ | 1 ≤ b ∧ b < n ∧ IsStrongPseudoprime n b}.ncard ∣
      {b : ℕ | 1 ≤ b ∧ b < n ∧ Nat.FermatPsp n b}.ncard ∧
    (sInf ((fun p => (p - 1).factorization 2) '' (n.primeFactors : Set ℕ)) = 1 ∨
      n.primeFactors.card = 1) ∧
    ((∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 4 = 3) ∨ IsPrimePow n))}

-- The exceptional set is nonempty: already the subgroup criterion fails at `221`.
example : 221 ∈ criteriaFail := by
  obtain ⟨hn, hc, ho, hsub⟩ := exceptional_221
  exact ⟨hn, hc, ho, fun h => hsub h.1⟩

-- For `15 - 1 = 2 * 7`, direct modular powers leave only the strong bases `1` and `14`.
private theorem strong_bases_15 :
    {b : ℕ | 1 ≤ b ∧ b < 15 ∧ IsStrongPseudoprime 15 b} = {1, 14} := by
  have hc : ¬Nat.Prime 15 := Nat.not_prime_mul (a := 3) (b := 5) (by decide) (by decide)
  have hpass (b : ℕ) : IsStrongPseudoprime 15 b ↔ (b : ZMod 15) ^ 7 = 1 ∨
      (b : ZMod 15) ^ 7 = -1 := by
    rw [isStrongPseudoprime_iff]
    constructor
    · rintro ⟨_, _, _, k, d, hkd, hd, h⟩
      have hsplit : 2 ^ k * d = 2 ^ (1 : ℕ) * 7 := hkd.symm
      obtain ⟨rfl, rfl⟩ := (Nat.two_pow_mul_odd_inj hd (by decide)).mp hsplit
      rcases h with h | ⟨i, hi, h⟩
      · exact Or.inl h
      · have : i = 0 := by omega
        simpa [this] using Or.inr (a := (b : ZMod 15) ^ 7 = 1) h
    · intro h
      refine ⟨by decide, hc, by decide, 1, 7, rfl, by decide, ?_⟩
      exact h.imp_right fun hh => ⟨0, by decide, by simpa using hh⟩
  ext b
  change (1 ≤ b ∧ b < 15 ∧ IsStrongPseudoprime 15 b) ↔ b ∈ ({1, 14} : Set ℕ)
  rw [hpass]
  by_cases hb : b < 15
  · interval_cases b <;> decide
  · simp only [hb, false_and, and_false, mem_insert_iff, mem_singleton_iff, false_iff]
    omega

-- The Fermat test accepts the four square roots of one modulo 15.
private theorem fermat_bases_15 :
    {b : ℕ | 1 ≤ b ∧ b < 15 ∧ Nat.FermatPsp 15 b} = {1, 4, 11, 14} := by
  ext b
  change (1 ≤ b ∧ b < 15 ∧ Nat.FermatPsp 15 b) ↔ b ∈ ({1, 4, 11, 14} : Set ℕ)
  by_cases hb : b < 15
  · interval_cases b <;> decide
  · simp only [hb, false_and, and_false, mem_insert_iff, mem_singleton_iff, false_iff]
    omega

-- In particular, the two strong bases divide the four Fermat bases in number.
-- The prime `3` witnesses the prime-divisor criterion.
example : {b : ℕ | 1 ≤ b ∧ b < 15 ∧ IsStrongPseudoprime 15 b}.ncard = 2 ∧
    {b : ℕ | 1 ≤ b ∧ b < 15 ∧ Nat.FermatPsp 15 b}.ncard = 4 ∧
    ∃ p : ℕ, p.Prime ∧ p ∣ 15 ∧ p % 4 = 3 := by
  refine ⟨?_, ?_, 3, by decide, by decide, by decide⟩
  · rw [strong_bases_15, Set.ncard_pair (by decide : (1 : ℕ) ≠ 14)]
  · rw [fermat_bases_15, Set.ncard_insert_of_notMem (by decide : (1 : ℕ) ∉ ({4, 11, 14} : Set ℕ)),
      Set.ncard_insert_of_notMem (by decide : (4 : ℕ) ∉ ({11, 14} : Set ℕ)),
      Set.ncard_pair (by decide : (11 : ℕ) ≠ 14)]

-- The valuations at `3` and `5` are different: the criterion uses the minimum, not the maximum.
example : sInf ((fun p => (p - 1).factorization 2) '' ((15 : ℕ).primeFactors : Set ℕ)) = 1 := by
  have hpf : (15 : ℕ).primeFactors = {3, 5} := by
    rw [show (15 : ℕ) = 3 * 5 by decide, Nat.primeFactors_mul (by decide) (by decide),
      (by decide : Nat.Prime 3).primeFactors, (by decide : Nat.Prime 5).primeFactors]
    decide
  have h3 : (3 - 1 : ℕ).factorization 2 = 1 := Nat.prime_two.factorization_self
  have h5 : (5 - 1 : ℕ).factorization 2 = 2 := Nat.factorization_pow_self (n := 2) Nat.prime_two
  rw [hpf, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    h3, h5]
  refine le_antisymm (Nat.sInf_le (by simp)) (le_csInf (by simp) ?_)
  simp

-- The criterion failures have arbitrarily small proportions below sufficiently large cutoffs.
example : ∀ᶠ N : ℕ in atTop, ((criteriaFail ∩ Iio N).ncard : ℝ) / N < 1 / 100 :=
  (Set.hasDensity_nat_iff.mp
    hasDensity_zero_strongPseudoprime_bases_conditions_fail).eventually_lt_const (by norm_num)
