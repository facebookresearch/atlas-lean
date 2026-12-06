/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Arithmetic facts

Small arithmetic helpers used by the QUIC codec developments.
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

theorem mod_mul_div (x a b : Nat) (ha : 0 < a) : x % (a * b) / a = x / a % b := by
  rw [Nat.mod_mul, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (Nat.mod_lt _ ha), Nat.zero_add]

theorem div_lt_of_lt_mul {m n k : Nat} (h : m < n * k) : m / n < k :=
  Nat.lt_of_not_le fun hk => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.mul_le_mul_left n hk) (Nat.mul_div_le m n)) h)

theorem pow_lt_pow_iff {a b : Nat} : 2 ^ a < 2 ^ b ↔ a < b :=
  ⟨fun h => Nat.lt_of_not_le fun hb => Nat.lt_irrefl _
      (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hb)),
    fun h => Nat.lt_of_lt_of_le (by rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := a); omega)
      (Nat.pow_le_pow_right (by decide) h)⟩
