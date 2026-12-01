/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Int.Defs
public import MathlibExt.NumberTheory.TribonacciSequenceWithInitialValues001
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The Tribonacci sequence in every third term of A077943 -/

namespace MetaMathlibExt

/-- **Tribonacci numbers from every third term of A077943.** Let $T_n$ be the Tribonacci
numbers, $T_0 = T_1 = 0$, $T_2 = 1$ and $T_{n+3} = T_{n+2} + T_{n+1} + T_n$. Let
$(y_n)_{n \ge 0}$ be a sequence of integers with $y_0 = y_1 = 0$, $y_2 = 1$ and
$y_{n+3} = 2y_{n+2} - 2y_{n+1} + 2y_n$ for all $n \ge 0$ (the sequence A077943). Then for
every $n \ge 0$, $2^{n+1} T_{n+2} = y_{3(n+1)}$.

Source: Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of
Integer Sequences 28 (2025), Article 25.3.5, Theorem 27 (`jis-2025-25.3.5-thm-27`). -/
public theorem two_pow_mul_tribonacci_eq (y : ℕ → ℤ) (hy0 : y 0 = 0) (hy1 : y 1 = 0)
    (hy2 : y 2 = 1) (hy : ∀ n, y (n + 3) = 2 * y (n + 2) - 2 * y (n + 1) + 2 * y n) (n : ℕ) :
    2 ^ (n + 1) * (tribonacci (n + 2) : ℤ) = y (3 * (n + 1)) := by
  let s (k : ℕ) : ℤ := y (3 * (k + 1))
  let t (k : ℕ) : ℤ := 2 ^ (k + 1) * (tribonacci (k + 2) : ℤ)
  -- Eliminating the terms between every third index gives the scaled recurrence.
  have hstride (m : ℕ) : y (m + 9) = 2 * y (m + 6) + 4 * y (m + 3) + 8 * y m := by
    linarith only [hy m, hy (m + 1), hy (m + 2), hy (m + 3), hy (m + 4), hy (m + 5), hy (m + 6)]
  have hs (k : ℕ) : s (k + 3) = 2 * s (k + 2) + 4 * s (k + 1) + 8 * s k := by
    dsimp [s]
    rw [show 3 * (k + 3 + 1) = 3 * (k + 1) + 9 by omega,
      show 3 * (k + 2 + 1) = 3 * (k + 1) + 6 by omega,
      show 3 * (k + 1 + 1) = 3 * (k + 1) + 3 by omega]
    exact hstride (3 * (k + 1))
  have ht (k : ℕ) : t (k + 3) = 2 * t (k + 2) + 4 * t (k + 1) + 8 * t k := by
    change (2 : ℤ) ^ (k + 1 + 3) * (tribonacci (k + 2 + 3) : ℤ) =
      2 * (2 ^ (k + 1 + 2) * (tribonacci (k + 2 + 2) : ℤ)) +
        4 * (2 ^ (k + 1 + 1) * (tribonacci (k + 2 + 1) : ℤ)) +
        8 * (2 ^ (k + 1) * (tribonacci (k + 2) : ℤ))
    rw [tribonacci.eq_4 (k + 2), Nat.cast_add, Nat.cast_add]
    simp only [pow_add, pow_one]
    ring
  have hinit : y 3 = 2 ∧ y 6 = 4 ∧ y 9 = 16 := by
    have h3 := hy 0
    have h4 := hy 1
    have h5 := hy 2
    have h6 := hy 3
    have h7 := hy 4
    have h8 := hy 5
    have h9 := hy 6
    norm_num at h3 h4 h5 h6 h7 h8 h9
    omega
  have agree (k : ℕ) : t k = s k ∧ t (k + 1) = s (k + 1) ∧ t (k + 2) = s (k + 2) := by
    induction k with
    | zero =>
      obtain ⟨h₀, h₁, h₂⟩ := hinit
      simpa [s, t, tribonacci] using And.intro h₀.symm (And.intro h₁.symm h₂.symm)
    | succ k ih =>
      obtain ⟨h₀, h₁, h₂⟩ := ih
      exact ⟨h₁, h₂, by rw [ht, hs, h₀, h₁, h₂]⟩
  exact (agree n).1

end MetaMathlibExt
