/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PseudoprimeBasesFermatNumbers

/-!
# Tests of the subgroup criterion for strong pseudoprime bases

The odd composites `9`, `25`, `91`, and `65` exercise the prime-power branch, the
valuation-one branch with several prime factors, and failure of the criterion.
For `25`, the least valuation exceeds one, so only the prime-power branch applies.

Source: Samuel S. Wagstaff, Jr., *Pseudoprimes and Fermat Numbers*, INTEGERS 24 (2024),
Article A23, Theorem 4.
-/

namespace MathlibExtTest.NumberTheory.PseudoprimeBasesFermatNumbers

open MetaMathlibExt

private theorem nine_has_subgroup :
    ∃ H : Subgroup (ZMod 9)ˣ,
      ∀ u : (ZMod 9)ˣ, u ∈ H ↔ IsStrongPseudoprime 9 (u : ZMod 9) := by
  have h := strongPseudoprime_bases_subgroup_tfae (n := 9) (by decide) (by decide) (by decide)
  exact (h.out 3 1).mp (Or.inr (by decide +kernel))

private theorem twenty_five_prime_power_branch :
    sInf ((fun p => (p - 1).factorization 2) '' ((25 : ℕ).primeFactors : Set ℕ)) = 2 ∧
      ∃ H : Subgroup (ZMod 25)ˣ,
        ∀ u : (ZMod 25)ˣ, u ∈ H ↔ IsStrongPseudoprime 25 (u : ZMod 25) := by
  have h := strongPseudoprime_bases_subgroup_tfae (n := 25) (by decide) (by decide) (by decide)
  have hp : (25 : ℕ).primeFactors = {5} := by decide +kernel
  constructor
  · simp only [hp, Finset.coe_singleton, Set.image_singleton, csInf_singleton]
    decide +kernel
  · exact (h.out 3 1).mp (Or.inr (by decide +kernel))

private theorem ninety_one_valuation_one_branch :
    (∃ H : Subgroup (ZMod 91)ˣ,
      ∀ u : (ZMod 91)ˣ, u ∈ H ↔ IsStrongPseudoprime 91 (u : ZMod 91)) ∧
      {b : ℕ | 1 ≤ b ∧ b < 91 ∧ IsStrongPseudoprime 91 b}.ncard ∣
        {b : ℕ | 1 ≤ b ∧ b < 91 ∧ Nat.FermatPsp 91 b}.ncard := by
  have h := strongPseudoprime_bases_subgroup_tfae (n := 91) (by decide) (by decide) (by decide)
  have hp : (∃ p : ℕ, p.Prime ∧ p ∣ 91 ∧ p % 4 = 3) ∨ IsPrimePow 91 :=
    Or.inl ⟨7, by decide, by decide, by decide⟩
  exact ⟨(h.out 4 1).mp hp, (h.out 4 2).mp hp⟩

private theorem sixty_five_fails_criterion :
    (¬∃ H : Subgroup (ZMod 65)ˣ,
      ∀ u : (ZMod 65)ˣ, u ∈ H ↔ IsStrongPseudoprime 65 (u : ZMod 65)) ∧
      ¬{b : ℕ | 1 ≤ b ∧ b < 65 ∧ IsStrongPseudoprime 65 b}.ncard ∣
        {b : ℕ | 1 ≤ b ∧ b < 65 ∧ Nat.FermatPsp 65 b}.ncard := by
  have h := strongPseudoprime_bases_subgroup_tfae (n := 65) (by decide) (by decide) (by decide)
  have hp : (65 : ℕ).primeFactors = {5, 13} := by decide +kernel
  have hbad : ¬(sInf ((fun p => (p - 1).factorization 2) ''
      ((65 : ℕ).primeFactors : Set ℕ)) = 1 ∨ (65 : ℕ).primeFactors.card = 1) := by
    simp only [hp, Finset.coe_insert, Finset.coe_singleton, Set.image_pair, csInf_pair]
    decide +kernel
  exact ⟨(h.out 1 3).not.mpr hbad, (h.out 2 3).not.mpr hbad⟩

end MathlibExtTest.NumberTheory.PseudoprimeBasesFermatNumbers
