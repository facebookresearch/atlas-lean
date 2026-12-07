/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryTriperfectSigmaBiunitaryTwoPowCases

/-!
# Tests for prime factors of the biunitary divisor sum of a power of `2`

Each branch of `MetaMathlibExt.sigmaBiunitary_two_pow_cases` on a concrete instance.
-/

namespace MathlibExtTest.NumberTheory.ArithmeticFunction.BiunitaryTriperfectSigmaBiunitaryTwoPowCases

-- Branch (a) at `e = 9`, `s = 5`, `δ = 0`: `σ**(2^9) = 31 * 33 = 1023 = 3 * 11 * 31`.
example : MetaMathlibExt.sigmaBiunitary (2 ^ 9) = 1023 := by decide

example : ∃ q, q.Prime ∧ q ∣ MetaMathlibExt.sigmaBiunitary (2 ^ 9) ∧ 5 < q := by
  have hσ : MetaMathlibExt.sigmaBiunitary (2 ^ 9) = 1023 := by decide
  have h := MetaMathlibExt.sigmaBiunitary_two_pow_cases 9 5 0 (by decide)
    (by decide) (by decide) (by decide) (by decide)
  rcases h with ⟨_, q₁, _, _, hp1, _, hd1, _, hlt1, _, _, _⟩ | h5 |
    ⟨q₁, q₂, _, hp1, _, hd1, _, hcls⟩
  · exact ⟨q₁, hp1, hd1, hlt1⟩
  · exfalso
    rw [hσ] at h5
    exact absurd h5 (by decide)
  · have hmem : q₁ ∈ ({q₁, q₂} : Finset ℕ) := by simp
    obtain ⟨hcase, _⟩ := hcls q₁ hmem
    rcases hcase with hcase | hcase | ⟨hlt, _⟩
    · exfalso
      rw [hcase] at hp1
      exact absurd hp1 (by decide)
    · exfalso
      rw [hcase] at hp1
      exact absurd hp1 (by decide)
    · exact ⟨q₁, hp1, hd1, hlt⟩

-- Branch (b) at `e = 7`, `s = 4`, `δ = 0`: `σ**(2^7) = 15 * 17 = 255 = 3 * 5 * 17`,
-- whose only prime factors are `3`, `5` and `17`, so neither (a) nor (c) can hold.
example : MetaMathlibExt.sigmaBiunitary (2 ^ 7) = 255 := by decide

example : 5 ∣ MetaMathlibExt.sigmaBiunitary (2 ^ 7) := by
  have hσ : MetaMathlibExt.sigmaBiunitary (2 ^ 7) = 255 := by decide
  have hdiv255 : ∀ q : ℕ, q.Prime → q ∣ 255 → q = 3 ∨ q = 5 ∨ q = 17 := by
    intro q hp hdvd
    have h255 : (255 : ℕ) = 3 * 5 * 17 := by decide
    rw [h255] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · rcases (Nat.dvd_prime Nat.prime_three).mp h with h1 | h3
        · exact absurd h1 hp.ne_one
        · exact Or.inl h3
      · rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h with h1 | h5
        · exact absurd h1 hp.ne_one
        · exact Or.inr (Or.inl h5)
    · rcases (Nat.dvd_prime (by decide : Nat.Prime 17)).mp h with h1 | h17
      · exact absurd h1 hp.ne_one
      · exact Or.inr (Or.inr h17)
  have h := MetaMathlibExt.sigmaBiunitary_two_pow_cases 7 4 0 (by decide)
    (by decide) (by decide) (by decide) (by decide)
  rcases h with ⟨_, q₁, _, _, hp1, _, hd1, _, hlt1, hle1, _, _⟩ | h5 |
    ⟨q₁, q₂, _, hp1, _, hd1, _, hcls⟩
  · -- Alternative (a) needs a prime in `(5, 15]` dividing `255`: impossible.
    rw [hσ] at hd1
    rcases hdiv255 q₁ hp1 hd1 with rfl | rfl | rfl <;> omega
  · exact h5
  · -- Alternative (c) needs `7`, `17` or a small prime: `7 ∤ 255`, `17` forces
    -- `δ = 1`, and no prime above `5` squares to at most `13`.
    have hmem : q₁ ∈ ({q₁, q₂} : Finset ℕ) := by simp
    obtain ⟨hcase, himp⟩ := hcls q₁ hmem
    have e7 : (2 : ℕ) ^ (4 - 1) - 1 = 7 := by decide
    have e17 : (2 : ℕ) ^ 4 + 1 = 17 := by decide
    have e13 : (2 : ℕ) ^ 4 - 3 = 13 := by decide
    rw [e7, e17] at hcase himp
    rw [e13] at hcase
    rcases hcase with rfl | rfl | ⟨hlt, hsq⟩
    · rw [hσ] at hd1
      exact absurd hd1 (by decide)
    · obtain ⟨_, h01⟩ := himp (Or.inr rfl)
      exact absurd h01 (by decide)
    · have h6 : 6 ≤ q₁ := by omega
      have h36 : (36 : ℕ) ≤ q₁ ^ 2 := by
        calc (36 : ℕ) = 6 ^ 2 := by decide
          _ ≤ q₁ ^ 2 := pow_le_pow_left₀ (Nat.zero_le 6) h6 2
      omega

example : 5 ∣ MetaMathlibExt.sigmaBiunitary (2 ^ 10) ∨
    ∃ q, q.Prime ∧ q ∣ MetaMathlibExt.sigmaBiunitary (2 ^ 10) ∧ 5 < q := by
  have h := MetaMathlibExt.sigmaBiunitary_two_pow_cases 10 6 1 (by decide)
    (by decide) (by decide) (by decide) (by decide)
  rcases h with ⟨h01, _⟩ | h5 | ⟨q₁, q₂, _, hp1, _, hd1, _, hcls⟩
  · exfalso
    exact absurd h01 (by decide)
  · exact Or.inl h5
  · have hmem : q₁ ∈ ({q₁, q₂} : Finset ℕ) := by simp
    obtain ⟨hcase, _⟩ := hcls q₁ hmem
    rcases hcase with hcase | hcase | ⟨hlt, _⟩
    · exact Or.inr ⟨q₁, hp1, hd1, by rw [hcase]; decide⟩
    · exfalso
      rw [hcase] at hp1
      exact absurd hp1 (by decide)
    · exact Or.inr ⟨q₁, hp1, hd1, hlt⟩

-- Branch (c) at `e = 6`, `s = 4`, `δ = 1`: `σ**(2^6) = 17 * 7 = 119 = 7 * 17`.
example : MetaMathlibExt.sigmaBiunitary (2 ^ 6) = 119 := by decide

example : ∃ q, q.Prime ∧ q ∣ MetaMathlibExt.sigmaBiunitary (2 ^ 6) ∧
    (q = 7 ∨ q = 17) := by
  have hσ : MetaMathlibExt.sigmaBiunitary (2 ^ 6) = 119 := by decide
  have h := MetaMathlibExt.sigmaBiunitary_two_pow_cases 6 4 1 (by decide)
    (by decide) (by decide) (by decide) (by decide)
  rcases h with ⟨h01, _⟩ | h5 | ⟨q₁, q₂, _, hp1, _, hd1, _, hcls⟩
  · exfalso
    exact absurd h01 (by decide)
  · exfalso
    rw [hσ] at h5
    exact absurd h5 (by decide)
  · have hmem : q₁ ∈ ({q₁, q₂} : Finset ℕ) := by simp
    obtain ⟨hcase, _⟩ := hcls q₁ hmem
    rcases hcase with hcase | hcase | ⟨hlt, hsq⟩
    · have h7 : q₁ = 7 := by
        rw [hcase]
        decide
      exact ⟨q₁, hp1, hd1, Or.inl h7⟩
    · have h17 : q₁ = 17 := by
        rw [hcase]
        decide
      exact ⟨q₁, hp1, hd1, Or.inr h17⟩
    · exfalso
      have hq6 : q₁ ≠ 6 := by
        rintro rfl
        exact (by decide : ¬ Nat.Prime 6) hp1
      have h7 : 7 ≤ q₁ := by omega
      have h49 : 49 ≤ q₁ ^ 2 := by
        calc (49 : ℕ) = 7 * 7 := by decide
          _ ≤ q₁ * q₁ := Nat.mul_le_mul h7 h7
          _ = q₁ ^ 2 := (pow_two q₁).symm
      have h16 : (2 : ℕ) ^ 4 = 16 := by decide
      omega

-- The `s ≡ 3 (mod 4)`, `δ = 1` path at `e = 20`, `s = 11`: alternative (a) is
-- excluded, and (c) would give a prime with `q ^ 2 ≤ 2 ^ 11 - 3`.
example : 5 ∣ MetaMathlibExt.sigmaBiunitary (2 ^ 20) ∨
    ∃ q, q.Prime ∧ q ∣ MetaMathlibExt.sigmaBiunitary (2 ^ 20) ∧ 5 < q ∧
      q ^ 2 ≤ 2 ^ 11 - 3 := by
  have h := MetaMathlibExt.sigmaBiunitary_two_pow_cases 20 11 1 (by decide)
    (by decide) (by decide) (by decide) (by decide)
  rcases h with ⟨h01, _⟩ | h5 | ⟨q₁, q₂, _, hp1, _, hd1, _, hcls⟩
  · exfalso
    exact absurd h01 (by decide)
  · exact Or.inl h5
  · have hmem : q₁ ∈ ({q₁, q₂} : Finset ℕ) := by simp
    obtain ⟨hcase, _⟩ := hcls q₁ hmem
    have e1023 : (2 : ℕ) ^ (11 - 1) - 1 = 1023 := by decide
    have e2049 : (2 : ℕ) ^ 11 + 1 = 2049 := by decide
    rw [e1023, e2049] at hcase
    rcases hcase with hcase | hcase | ⟨hlt, hsq⟩
    · exfalso
      rw [hcase] at hp1
      have h3 : (3 : ℕ) ∣ 1023 := by decide
      rcases (Nat.dvd_prime hp1).mp h3 with h | h <;> omega
    · exfalso
      rw [hcase] at hp1
      have h3 : (3 : ℕ) ∣ 2049 := by decide
      rcases (Nat.dvd_prime hp1).mp h3 with h | h <;> omega
    · exact Or.inr ⟨q₁, hp1, hd1, hlt, hsq⟩

end MathlibExtTest.NumberTheory.ArithmeticFunction.BiunitaryTriperfectSigmaBiunitaryTwoPowCases
