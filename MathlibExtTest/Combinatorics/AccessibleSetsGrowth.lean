/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AccessibleSetsGrowth

/-! # Tests for eventual growth and two-accessibility -/

namespace MetaMathlibExt.not_two_accessible_of_growth

-- The first gap ratio is two. The growth factor four is attained from the second gap onwards.
private def gaps : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 * 4 ^ n

example : ¬ IsRAccessible 2 (Set.range gaps) := by
  refine not_two_accessible_of_growth _ gaps ?_ rfl (by decide) 1 (by norm_num) 2 (by decide) ?_
  · apply strictMono_nat_of_lt_succ
    intro n
    cases n with
    | zero => decide
    | succ n =>
      simp only [gaps, pow_succ]
      have : 0 < 4 ^ n := pow_pos (by decide) _
      omega
  · intro n hn
    cases n with
    | zero => omega
    | succ n =>
      simp [gaps, pow_succ]
      linarith

end MetaMathlibExt.not_two_accessible_of_growth

namespace MetaMathlibExt

-- A gap that is a power of three is odd, so parity already separates the first two terms.
example (x : Fin 3 → ℕ+) (h : IsDAP (Set.range fun n : ℕ => (3 : ℕ) ^ n) 3 x) :
    (x 0 : ℕ) % 2 ≠ (x 1 : ℕ) % 2 := by
  obtain ⟨a, _, ⟨n, rfl⟩, hx⟩ := (isDAP_iff _ _ _).mp h
  have h0 : (x 0 : ℕ) = a := by simpa using hx 0
  have h1 : (x 1 : ℕ) = a + 3 ^ n := by simpa using hx 1
  obtain ⟨k, hk⟩ := (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow (n := n)
  omega

-- The theorem applies even when every growth bound is attained exactly.
example : ¬ IsRLarge 2 (Set.range fun n : ℕ => (3 : ℕ) ^ n) := by
  refine not_two_large_of_triple_growth _ (fun n => 3 ^ n) ?_ rfl (by decide) ?_
  · apply strictMono_nat_of_lt_succ
    intro n
    have hp : 0 < (3 : ℕ) ^ n := pow_pos (by decide) _
    simp only [pow_succ]
    omega
  · intro n
    simp [pow_succ, Nat.mul_comm]

end MetaMathlibExt
