/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LeonardoPCompanionQPowApply
import Mathlib.Data.Nat.ModEq

/-!
# Relation between the two Leonardo auxiliary sequences

The periodic forcing terms in the already established recurrences show that B(n+1)-A(n)
is precisely the indicator of multiples of p. Source: Kuhapatanakul and Ruankong,
*On Generalized Leonardo p-Numbers*, JIS 27 (2024), Article 24.4.6, Proposition 8.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.LeonardoPWanted

private theorem relation_mod_one (p m : ℕ) :
    (m + 1) % p = 1 % p ↔ m % p = 0 := by
  change Nat.ModEq p (m + 1) (0 + 1) ↔ m % p = 0
  constructor
  · intro h
    simpa only [Nat.ModEq, Nat.zero_mod] using Nat.ModEq.add_right_cancel' 1 h
  · intro h
    exact (show Nat.ModEq p m 0 by simpa only [Nat.ModEq, Nat.zero_mod] using h).add_right 1

private theorem relation_mod_two (p m : ℕ) :
    (m + 1) % p = 2 % p ↔ m % p = 1 % p := by
  change Nat.ModEq p (m + 1) (1 + 1) ↔ Nat.ModEq p m 1
  exact ⟨Nat.ModEq.add_right_cancel' 1, fun h => h.add_right 1⟩

private theorem seqBZ_succ_eq_seqAZ_add_indicator (p : ℕ) (hp : 2 ≤ p) (n : ℕ) :
    seqBZ p ((n : ℤ) + 1) = seqAZ p (n : ℤ) + (if n % p = 0 then 1 else 0) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnp : n ≤ p
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [seqAZ_of_mem_zero p 0 (by omega) le_rfl,
          seqBZ_of_mem_one_mid p 1 (by omega) (by omega)]
      · rcases lt_or_eq_of_le hnp with hlt | he
        · rw [seqAZ_of_mem_one p n (by omega) (by omega),
            seqBZ_of_mem_one_mid p ((n : ℤ) + 1) (by omega) (by omega),
            Nat.mod_eq_of_lt hlt, ite_eq_right (by omega : n ≠ 0), add_zero]
        · subst n
          have hb : seqBZ p ((p : ℤ) + 1) = 2 := by
            have h := seqBZ_rec p (by omega) ((p : ℤ) + 1)
            rw [show (p : ℤ) + 1 - 1 = p by omega,
              show (p : ℤ) + 1 - p = 1 by omega,
              show (p : ℤ) + 1 - 2 * p - 1 = -(p : ℤ) by omega,
              seqBZ_of_mem_one_mid p p (by omega) le_rfl,
              seqBZ_of_mem_one_mid p 1 le_rfl (by omega),
              seqBZ_of_mem_zero p (-(p : ℤ)) le_rfl (by omega) (by omega)] at h
            simpa only [sub_zero, one_add_one_eq_two] using h
          rw [hb, seqAZ_of_mem_one p p (by omega) le_rfl, Nat.mod_self]
          simp
    · have hA := seqAZ_recurrence p n hp (by omega)
      have hB := seqBZ_recurrence p (n + 1) hp (by omega)
      have h₁ := ih (n - 1) (by omega)
      have h₂ := ih (n - p - 1) (by omega)
      rw [show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega, sub_add_cancel] at h₁
      rw [show ((n - p - 1 : ℕ) : ℤ) = (n : ℤ) - p - 1 by omega,
        sub_add_cancel] at h₂
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
        show (n : ℤ) + 1 - p - 1 = (n : ℤ) - p by omega] at hB
      have hmod₂ : (n - p - 1) % p = (n - 1) % p := by
        have he : n - 1 = (n - p - 1) + p := by omega
        conv_rhs => rw [he]
        simp only [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
      have hmod₁ : (n - 1) % p = 0 ↔ n % p = 1 % p := by
        simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
          (relation_mod_one p (n - 1)).symm
      simp only [relation_mod_one, relation_mod_two] at hB
      simp only [hmod₂, hmod₁] at h₁ h₂
      simp only [Nat.mod_eq_of_lt (by omega : 1 < p)] at hA hB h₁ h₂
      split_ifs at hA hB h₁ h₂ ⊢ <;> omega

/-- **Relation between the sequences $A_p$ and $B_p$.** For natural numbers $p \ge 2$ and $n$,
the auxiliary sequences $A_p$ and $B_p$ satisfy $A_p(n) = B_p(n+1) - 1$ if $p$ divides $n$, and
$A_p(n) = B_p(n+1)$ otherwise.

Source: "On Generalized Leonardo `p`-Numbers", Journal
of Integer Sequences 27 (2024), Article 24.4.6,
Proposition 8. -/
theorem seqAZ_eq_seqBZ (p n : ℕ) (hp : 2 ≤ p) :
    seqAZ p (n : ℤ) =
      if n % p = 0 then seqBZ p ((n : ℤ) + 1) - 1
      else seqBZ p ((n : ℤ) + 1) := by
  have h := seqBZ_succ_eq_seqAZ_add_indicator p hp n
  split_ifs at h ⊢ <;> omega

end MathlibExt.NumberTheory.LeonardoPWanted
