/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Ref
public import Mathlib.Tactic.IntervalCases

/-!
# The arithmetic perfect-power test

Binary search keeps $lo^b \le n < hi^b$ and halves $hi - lo$, so `rootFloor n b` is the floor of
the $b$-th root of $n$, and `perfectPowerRef n` decides whether $n \ge 2$ is a perfect power.
-/

public section

namespace Cslib.Algorithms.Lean.AKS.Ref

/-- **Binary search for an integer root.** If $lo^b \le n < hi^b$ with $b \ne 0$ and
$hi - lo \le 2^{fuel}$, then the search returns $x$ with $x^b \le n < (x + 1)^b$. -/
theorem rootSearch_spec (n b : ℕ) (hb : b ≠ 0) (fuel lo hi : ℕ) (hlo : lo ^ b ≤ n)
    (hhi : n < hi ^ b) (hgap : hi - lo ≤ 2 ^ fuel) :
    rootSearch n b fuel lo hi ^ b ≤ n ∧ n < (rootSearch n b fuel lo hi + 1) ^ b := by
  induction fuel generalizing lo hi with
  | zero =>
    have hlt : lo < hi := (Nat.pow_lt_pow_iff_left hb).1 (hlo.trans_lt hhi)
    have : hi = lo + 1 := by simp at hgap; omega
    subst this
    exact ⟨hlo, hhi⟩
  | succ k ih =>
    have hlt : lo < hi := (Nat.pow_lt_pow_iff_left hb).1 (hlo.trans_lt hhi)
    rw [rootSearch]
    split_ifs with h1 h2
    · exact ih _ _ h2 hhi (by rw [pow_succ] at hgap; omega)
    · exact ih _ _ hlo (by omega) (by rw [pow_succ] at hgap; omega)
    · have : hi = lo + 1 := by omega
      subst this
      exact ⟨hlo, hhi⟩

/-- **Integer roots.** For $b \ne 0$, `rootFloor n b` is the floor $x$ of the $b$-th root of $n$:
$x^b \le n < (x + 1)^b$. -/
theorem rootFloor_spec (n b : ℕ) (hb : b ≠ 0) :
    rootFloor n b ^ b ≤ n ∧ n < (rootFloor n b + 1) ^ b := by
  refine rootSearch_spec n b hb _ _ _ (by simp [hb]) ?_ ?_
  · exact (Nat.lt_succ_self n).trans_le (Nat.le_self_pow hb _)
  · have := Nat.lt_size_self n
    rw [pow_succ]; omega

/-- **Exact roots.** For $b \ne 0$, $n$ is a $b$-th power exactly when the floor of its $b$-th
root, raised to the power $b$, is $n$. -/
theorem rootFloor_pow_eq_iff (n b : ℕ) (hb : b ≠ 0) :
    rootFloor n b ^ b = n ↔ ∃ a, a ^ b = n := by
  refine ⟨fun h => ⟨_, h⟩, ?_⟩
  rintro ⟨a, rfl⟩
  obtain ⟨h1, h2⟩ := rootFloor_spec (a ^ b) b hb
  have e1 := (Nat.pow_le_pow_iff_left hb).1 h1
  have e2 := (Nat.pow_lt_pow_iff_left hb).1 h2
  rw [show rootFloor (a ^ b) b = a by omega]

/-- **The arithmetic perfect-power test.** For $n \ge 2$, `perfectPowerRef n` is true exactly
when $n$ is a perfect power: a power $a^b = n$ with $b \ge 2$ has $a \ge 2$, so
$2^b \le n < 2^{\operatorname{size}(n)}$, and the exponents $2, \dots, \operatorname{size}(n)$
suffice. -/
theorem perfectPowerRef_eq_true_iff (n : ℕ) (hn : 2 ≤ n) :
    perfectPowerRef n = true ↔ IsPerfectPower n := by
  rw [perfectPowerRef, List.any_eq_true, IsPerfectPower]
  simp only [List.mem_range'_1, beq_iff_eq]
  constructor
  · rintro ⟨b, ⟨h1, -⟩, h⟩
    obtain ⟨a, ha⟩ := (rootFloor_pow_eq_iff n b (by omega)).1 h
    exact ⟨a, b, h1, ha⟩
  · rintro ⟨a, b, hb, rfl⟩
    have ha : 2 ≤ a := by
      rcases Nat.lt_or_ge a 2 with h | h
      · interval_cases a <;> simp [Nat.zero_pow (by omega : 0 < b)] at hn
      · exact h
    have hlt : b < Nat.size (a ^ b) :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1
        ((Nat.pow_le_pow_left ha b).trans_lt (Nat.lt_size_self _))
    exact ⟨b, ⟨hb, by omega⟩, (rootFloor_pow_eq_iff _ b (by omega)).2 ⟨a, rfl⟩⟩

end Cslib.Algorithms.Lean.AKS.Ref
