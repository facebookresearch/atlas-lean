/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.LahNumber
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-!
# Recurrences of the unsigned Lah numbers

For the unsigned Lah numbers of `MathlibExt.Combinatorics.Enumerative.LahNumber`, which are
`L(n, k) = (n - 1).choose (k - 1) * n ! / k !` for `1 ≤ k ≤ n`, with `L(0, 0) = 1` and `L(n, k) = 0`
otherwise, this file proves the cleared closed form
`L(n + 1, k + 1) * (k + 1)! = n.choose k * (n + 1)!`, the values `L(n, n) = 1` and `L(n, k) = 0`
for `n < k`, the positivity of `L(n, k)` for `1 ≤ k ≤ n`, and the two recurrences

* `(n - k) * L(n, k) = k * (k + 1) * L(n, k + 1)`, which moves `k`, and
* `(n + 1 - k) * L(n + 1, k) = (n + 1) * n * L(n, k)`, which moves `n`,

valid for all natural numbers, with truncated subtraction. Both follow from the closed form and
the absorption identities `Nat.choose_succ_right_eq` and `Nat.choose_mul_succ_eq`.
-/

@[expose] public section

namespace MetaMathlibExt

open Nat

-- The closed form cleared of its denominator: `L(n + 1, k + 1) (k + 1)! = C(n, k) (n + 1)!`.
theorem unsignedLahNumber_succ_succ_mul_factorial (n k : ℕ) :
    unsignedLahNumber (n + 1) (k + 1) * (k + 1)! = n.choose k * (n + 1)! := by
  rcases le_or_gt k n with hkn | hkn
  · exact Nat.div_mul_cancel
      (Dvd.dvd.mul_left (Nat.factorial_dvd_factorial (by omega)) _)
  · simp [unsignedLahNumber, Nat.choose_eq_zero_of_lt hkn]

-- `L(n, k) = 0` when `n < k`.
theorem unsignedLahNumber_eq_zero_of_lt {n k : ℕ} (h : n < k) : unsignedLahNumber n k = 0 := by
  match n, k with
  | 0, 0 => omega
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | n + 1, k + 1 => simp [unsignedLahNumber, Nat.choose_eq_zero_of_lt (by omega : n < k)]

-- `L(n, n) = 1`.
theorem unsignedLahNumber_self (n : ℕ) : unsignedLahNumber n n = 1 := by
  cases n with
  | zero => rfl
  | succ n =>
    have h := unsignedLahNumber_succ_succ_mul_factorial n n
    rw [Nat.choose_self, one_mul] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) (by rw [h, one_mul])

-- `L(n, k) > 0` when `1 ≤ k ≤ n`.
theorem unsignedLahNumber_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : 0 < unsignedLahNumber n k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := unsignedLahNumber_succ_succ_mul_factorial m j
  have hpos : 0 < m.choose j * (m + 1)! :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.factorial_pos _)
  rw [← h] at hpos
  exact Nat.pos_of_mul_pos_right hpos

-- The recurrence in `k`: `(n - k) L(n, k) = k (k + 1) L(n, k + 1)`.
theorem sub_mul_unsignedLahNumber (n k : ℕ) :
    (n - k) * unsignedLahNumber n k = k * (k + 1) * unsignedLahNumber n (k + 1) := by
  match n, k with
  | 0, k => simp [unsignedLahNumber_eq_zero_of_lt (Nat.succ_pos k)]
  | n + 1, 0 => simp [unsignedLahNumber]
  | n + 1, j + 1 =>
    have h₁ := unsignedLahNumber_succ_succ_mul_factorial n j
    have h₂ := unsignedLahNumber_succ_succ_mul_factorial n (j + 1)
    have hc := Nat.choose_succ_right_eq n j
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (j + 2))
    rw [Nat.factorial_succ (j + 1)]
    calc (n + 1 - (j + 1)) * unsignedLahNumber (n + 1) (j + 1) * ((j + 1 + 1) * (j + 1)!)
        = (j + 2) * ((n - j) * (unsignedLahNumber (n + 1) (j + 1) * (j + 1)!)) := by
          rw [show n + 1 - (j + 1) = n - j by omega]; ring
      _ = (j + 2) * (n.choose j * (n - j)) * (n + 1)! := by rw [h₁]; ring
      _ = (j + 2) * (n.choose (j + 1) * (j + 1)) * (n + 1)! := by rw [hc]
      _ = (j + 1) * (j + 1 + 1) * unsignedLahNumber (n + 1) (j + 1 + 1) *
            ((j + 1 + 1) * (j + 1)!) := by
          rw [← Nat.factorial_succ (j + 1)]
          calc (j + 2) * (n.choose (j + 1) * (j + 1)) * (n + 1)!
              = (j + 1) * (j + 2) * (n.choose (j + 1) * (n + 1)!) := by ring
            _ = (j + 1) * (j + 2) * (unsignedLahNumber (n + 1) (j + 1 + 1) * (j + 1 + 1)!) := by
                rw [h₂]
            _ = _ := by ring

-- The recurrence in `n`: `(n + 1 - k) L(n + 1, k) = (n + 1) n L(n, k)`.
theorem sub_mul_unsignedLahNumber_succ (n k : ℕ) :
    (n + 1 - k) * unsignedLahNumber (n + 1) k = (n + 1) * n * unsignedLahNumber n k := by
  match n, k with
  | n, 0 =>
    cases n with
    | zero => rfl
    | succ n => simp [unsignedLahNumber]
  | 0, j + 1 => simp
  | m + 1, j + 1 =>
    have h₁ := unsignedLahNumber_succ_succ_mul_factorial (m + 1) j
    have h₂ := unsignedLahNumber_succ_succ_mul_factorial m j
    have hc := Nat.choose_mul_succ_eq m j
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (j + 1))
    calc (m + 1 + 1 - (j + 1)) * unsignedLahNumber (m + 1 + 1) (j + 1) * (j + 1)!
        = (m + 1 - j) * (unsignedLahNumber (m + 1 + 1) (j + 1) * (j + 1)!) := by
          rw [show m + 1 + 1 - (j + 1) = m + 1 - j by omega]; ring
      _ = ((m + 1).choose j * (m + 1 - j)) * (m + 2)! := by rw [h₁]; ring
      _ = (m.choose j * (m + 1)) * ((m + 2) * (m + 1)!) := by
          rw [← hc, Nat.factorial_succ (m + 1)]
      _ = (m + 2) * (m + 1) * (unsignedLahNumber (m + 1) (j + 1) * (j + 1)!) := by
          rw [h₂]; ring
      _ = _ := by ring

end MetaMathlibExt
