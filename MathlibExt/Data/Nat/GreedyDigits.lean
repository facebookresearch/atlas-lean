/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Greedy digits for natural place values
-/

namespace MetaMathlibExt

open Finset

/-- **Greedy digits for natural place values.** Let `R` be a strictly increasing sequence of
natural weights with `R 0 = 1`, and let `n` and `t` be natural numbers with `t < R n`. Then there
are natural digits $a_k$ such that $\sum_{k<m} a_k R_k < R_m$ for every natural number $m$, and
the sum equals $t$ whenever $m \ge n$. -/
public lemma exists_nat_greedy_digits (R : ℕ → ℕ) (h₀ : R 0 = 1) (hmono : StrictMono R)
    (n t : ℕ) (ht : t < R n) :
    ∃ a : ℕ → ℕ, ∀ m, (∑ k ∈ range m, a k * R k) < R m ∧
      (n ≤ m → (∑ k ∈ range m, a k * R k) = t) := by
  have hpos (m : ℕ) : 0 < R m := by
    have := hmono.monotone (Nat.zero_le m)
    omega
  induction n generalizing t with
  | zero =>
    have ht₀ : t = 0 := by omega
    exact ⟨fun _ ↦ 0, fun m ↦ by simp [ht₀, hpos m]⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih (t % R n) (Nat.mod_lt _ (hpos n))
    refine ⟨fun k ↦ a k + if k = n then t / R n else 0, fun m ↦ ?_⟩
    simp only [Nat.add_mul, ite_mul, Nat.zero_mul, sum_add_distrib, sum_ite_eq', mem_range]
    by_cases hnm : n < m
    · rw [ite_eq_left hnm, (ha m).2 hnm.le, Nat.mod_add_div']
      exact ⟨ht.trans_le (hmono.monotone hnm), fun _ ↦ rfl⟩
    · simp [hnm, (ha m).1, show ¬ n + 1 ≤ m from by omega]

end MetaMathlibExt
