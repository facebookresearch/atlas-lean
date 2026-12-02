/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.SuranyiFactorialEquation.Statement
public import Mathlib.Tactic.NormNum

@[expose] public section

open OpenConjectures.NumberTheory.SuranyiFactorialEquation

example : (10 : ℕ).factorial = (7 : ℕ).factorial * (6 : ℕ).factorial := by decide
-- Trivial factorial solutions are excluded by the source's a+1<n bound.
example : (6 : ℕ).factorial = (5 : ℕ).factorial * (3 : ℕ).factorial := by decide
example : ¬ (5 + 1 < (6 : ℕ)) := by decide
example : ((10, 7, 6) : ℕ × ℕ × ℕ) ∈
    {(n, a, b) : ℕ × ℕ × ℕ | n.factorial = a.factorial * b.factorial ∧
      1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 < n} := by decide
example (h : suranyi_nontrivial_factorial_product_unique) (n a b : ℕ)
    (heq : n.factorial = a.factorial * b.factorial) (hn : 1 < n) (ha : 1 < a)
    (hb : 1 < b) (hab : b ≤ a) (ha_n : a + 1 < n) : n = 10 ∧ a = 7 ∧ b = 6 := by
  have hm : (n, a, b) ∈ ({(10, 7, 6)} : Set (ℕ × ℕ × ℕ)) :=
    h ▸ (show (n, a, b) ∈ {(n, a, b) : ℕ × ℕ × ℕ |
      n.factorial = a.factorial * b.factorial ∧ 1 < n ∧ 1 < a ∧ 1 < b ∧
        b ≤ a ∧ a + 1 < n} from ⟨heq, hn, ha, hb, hab, ha_n⟩)
  simpa only [Set.mem_singleton_iff, Prod.mk.injEq] using hm
