/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# `∑_{k=r}^{n} C(k, r) / k = C(n, r) / r`

For `0 < r ≤ n`, `∑_{k = r}^{n} C(k, r) / k = C(n, r) / r` (from `C(k, r) / k = C(k - 1, r - 1) / r` and
the hockey-stick identity).

## Main declarations

* `Nat.sum_Icc_choose_div_eq_choose_div`
-/

@[expose] public section

open Finset Nat

private lemma sum_choose_pred_eq (r n : ℕ) (hr : 0 < r) (hrn : r ≤ n) :
    ∑ k ∈ Finset.Icc r n, Nat.choose (k - 1) (r - 1) = Nat.choose n r := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : r ≤ n
    · rw [Finset.sum_Icc_succ_top (by omega : r ≤ n + 1)]
      simp only [Nat.add_sub_cancel]
      rw [ih h]
      have heq : (n + 1).choose r = n.choose (r - 1) + n.choose r := by
        have := Nat.choose_succ_succ n (r - 1)
        have h2 : (r - 1).succ = r := Nat.succ_pred_eq_of_pos hr
        rw [h2] at this
        linarith
      linarith
    · have hrn : r = n + 1 := by omega
      subst hrn
      simp [Finset.Icc_self]

namespace Nat

/-- For `0 < r ≤ n`, `∑_{k ∈ [r, n]} C(k, r) / k = C(n, r) / r` in `ℚ`. -/
theorem sum_Icc_choose_div_eq_choose_div (r n : ℕ) (hr : 0 < r) (hrn : r ≤ n) :
    ∑ k ∈ Finset.Icc r n, ((Nat.choose k r : ℚ) / (k : ℚ)) = (Nat.choose n r : ℚ) / (r : ℚ) := by
  have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have step1 : ∀ k ∈ Finset.Icc r n, ((Nat.choose k r : ℚ) / (k : ℚ)) =
      (Nat.choose (k - 1) (r - 1) : ℚ) / (r : ℚ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_pos : 0 < k := by omega
    have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have identity : (k : ℚ) * (Nat.choose (k - 1) (r - 1) : ℚ) = (Nat.choose k r : ℚ) * (r : ℚ) := by
      have h := Nat.add_one_mul_choose_eq (k - 1) (r - 1)
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
      have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
      rw [hk1, hr1] at h
      exact_mod_cast h
    field_simp
    linarith
  rw [Finset.sum_congr rfl step1, ← Finset.sum_div]
  congr 1
  have h := sum_choose_pred_eq r n hr hrn
  exact_mod_cast h

end Nat
