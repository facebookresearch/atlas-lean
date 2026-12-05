/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Schatunowsky

/-! # Tests for Schatunowsky's theorem -/

open MetaMathlibExt

-- The largest listed value satisfies the coprimality criterion.
example {b : ℕ} (hb : 1 < b) (hlt : b < 30) (hcop : Nat.Coprime 30 b) : b.Prime := by
  have h : 30 ∈ {a : ℕ | 2 ≤ a ∧ ∀ k : ℕ, 1 < k → k < a → a.Coprime k → k.Prime} := by
    rw [nat_schatunowsky]
    simp
  exact h.2 b hb hlt hcop

-- Beyond the last listed value there is always a smaller composite coprime to the input.
example {a : ℕ} (ha : 30 < a) : ∃ b : ℕ, 1 < b ∧ b < a ∧ a.Coprime b ∧ ¬ b.Prime := by
  by_contra! h
  have hmem : a ∈ {n : ℕ | 2 ≤ n ∧ ∀ b : ℕ, 1 < b → b < n → n.Coprime b → b.Prime} :=
    ⟨by omega, h⟩
  rw [nat_schatunowsky] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  omega

-- At ℓ = 0 the condition at a = 2 is vacuous.
example : 2 ∈ {a : ℕ | ∀ b : ℕ, 1 < b → b < a → Nat.Coprime a b →
    ArithmeticFunction.cardFactors b ≤ 0} := by
  intro b hb hlt _
  omega

-- At a = 3 the witness b = 2 is coprime and contributes one prime factor.
example : 3 ∉ {a : ℕ | ∀ b : ℕ, 1 < b → b < a → Nat.Coprime a b →
    ArithmeticFunction.cardFactors b ≤ 0} := by
  intro h
  have hbound := h 2 (by decide) (by decide) (by decide)
  have hcount : ArithmeticFunction.cardFactors 2 = 1 := by
    simpa only [pow_one] using
      ArithmeticFunction.cardFactors_apply_prime_pow (k := 1) Nat.prime_two
  omega

-- At ℓ = 1, the witness 4 for a = 5 counts the factor 2 twice.
example : 5 ∉ {a : ℕ | ∀ b : ℕ, 1 < b → b < a → Nat.Coprime a b →
    ArithmeticFunction.cardFactors b ≤ 1} := by
  intro h
  have hbound := h (2 ^ 2) (by decide) (by decide) (by decide)
  rw [ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two] at hbound
  omega

-- A client can take the finite set at the threshold ℓ = 0.
example : {a : ℕ | ∀ b : ℕ, 1 < b → b < a → Nat.Coprime a b →
    ArithmeticFunction.cardFactors b ≤ 0}.Finite := nat_iwata_finite 0
