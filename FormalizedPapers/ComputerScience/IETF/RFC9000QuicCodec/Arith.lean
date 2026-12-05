/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Arithmetic facts without `Classical.choice`

Core Lean proves these statements through lemmas that use `Classical.choice`
(`Nat.mod_mul`, `Nat.and_two_pow_sub_one_eq_mod`, `Nat.log2_two_mul`, ...). The proofs
here use only `propext` and `Quot.sound`.
-/

namespace Quic

/-- `omega` on goals and hypotheses it handles without `Classical.choice`: conjunction and
`↔` goals are split, negated goals introduced, and negated conjunctions in hypotheses
turned into disjunctions. -/
scoped macro (name := omegaNc) "omega_nc" : tactic => `(tactic|
  (repeat' (first | apply And.intro | apply Iff.intro)
   all_goals (try intro)
   all_goals (try simp only [Decidable.not_and_iff_not_or_not] at *)
   all_goals omega))

end Quic

namespace Quic.Arith

theorem mod_mul (x a b : Nat) : x % (a * b) = x % a + a * (x / a % b) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp only [Nat.mul_zero, Nat.mod_zero]; exact (Nat.mod_add_div x a).symm
  have h1 := Nat.div_add_mod x a
  have h2 := Nat.div_add_mod (x / a) b
  have hle : a * (x / a % b + 1) ≤ a * b := Nat.mul_le_mul_left _ (Nat.mod_lt _ hb)
  have hlt : x % a + a * (x / a % b) < a * b := by
    have := Nat.mod_lt x ha; rw [Nat.mul_add, Nat.mul_one] at hle; omega
  have heq : x = x % a + a * (x / a % b) + a * b * (x / a / b) := by
    conv => lhs; rw [← h1, ← h2]
    simp only [Nat.mul_add, Nat.mul_assoc]; omega
  conv => lhs; rw [heq]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem mod_mul_div (x a b : Nat) (ha : 0 < a) : x % (a * b) / a = x / a % b := by
  rw [mod_mul, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (Nat.mod_lt _ ha), Nat.zero_add]

theorem div_lt_of_lt_mul {m n k : Nat} (h : m < n * k) : m / n < k :=
  Nat.lt_of_not_le fun hk => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.mul_le_mul_left n hk) (Nat.mul_div_le m n)) h)

theorem pow_lt_pow_iff {a b : Nat} : 2 ^ a < 2 ^ b ↔ a < b :=
  ⟨fun h => Nat.lt_of_not_le fun hb => Nat.lt_irrefl _
      (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hb)),
    fun h => Nat.lt_of_lt_of_le (by rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := a); omega)
      (Nat.pow_le_pow_right (by decide) h)⟩

theorem log2_two_mul {n : Nat} (h : n ≠ 0) : Nat.log2 (2 * n) = Nat.log2 n + 1 := by
  have h1 := Nat.lt_log2_self (n := n)
  have h2 := Nat.log2_self_le h
  have hlt : Nat.log2 (2 * n) < Nat.log2 n + 2 :=
    (Nat.log2_lt (by omega)).2 (by rw [Nat.pow_succ]; omega)
  have hge : ¬Nat.log2 (2 * n) < Nat.log2 n + 1 := fun hl =>
    absurd ((Nat.log2_lt (by omega)).1 hl) (by rw [Nat.pow_succ]; omega)
  omega

theorem testBit_two_pow_sub_one (n i : Nat) : (2 ^ n - 1).testBit i = decide (i < n) := by
  by_cases h : i < n
  · have hp : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hle : 2 ^ i * 1 ≤ 2 ^ i * 2 ^ (n - i) := Nat.mul_le_mul_left _ Nat.one_le_two_pow
    have hs : 2 ^ n - 1 = 2 ^ i * (2 ^ (n - i) - 1) + (2 ^ i - 1) := by
      rw [hp, Nat.mul_sub, Nat.mul_one]; have := Nat.one_le_two_pow (n := i); omega
    have hodd : (2 ^ (n - i) - 1) % 2 = 1 := by
      have : 2 ^ (n - i) = 2 * 2 ^ (n - i - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      have := Nat.one_le_two_pow (n := n - i - 1); omega
    rw [hs, Nat.testBit_two_pow_mul_add _ (by have := Nat.one_le_two_pow (n := i); omega),
      ite_eq_right (Nat.lt_irrefl _), Nat.sub_self, Nat.testBit_zero, hodd]
    simp [h]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by have := Nat.one_le_two_pow (n := n); omega)
      (Nat.pow_le_pow_right (by decide) (by omega : n ≤ i)))]
    simp [h]

theorem and_two_pow_sub_one (x n : Nat) : x &&& (2 ^ n - 1) = x % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  cases decide (i < n) <;> cases x.testBit i <;> rfl

end Quic.Arith
