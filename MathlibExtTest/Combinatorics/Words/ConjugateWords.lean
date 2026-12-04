/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.ConjugateWords

/-! # Tests for the conjugacy equation `x z = z y` -/

open MetaMathlibExt

/-- `ab · aba = aba · ba`, solved by `u = a`, `v = b` and `k = 1`. -/
example : ∃ (u v : List Char) (k : Nat), "ab".toList = u ++ v ∧ "ba".toList = v ++ u ∧
    "aba".toList = (List.replicate k (u ++ v)).flatten ++ u :=
  (append_eq_append_iff_conjugate (by decide)).1 (by decide)

/-- The solution `u = a`, `v = b`, `k = 2` gives `ab · ababa = ababa · ba`. -/
example : "ab".toList ++ "ababa".toList = "ababa".toList ++ "ba".toList :=
  (append_eq_append_iff_conjugate (by decide)).2 ⟨['a'], ['b'], 2, rfl, rfl, rfl⟩

/-- `ab` and `aa` are not conjugate, so `ab · z = z · aa` has no solution `z`. -/
example (z : List Char) : "ab".toList ++ z ≠ z ++ "aa".toList := by
  intro h
  obtain ⟨u, v, k, huv, hvu, -⟩ := (append_eq_append_iff_conjugate (by decide)).1 h
  have h₁ := congrArg (List.count 'b') huv
  have h₂ := congrArg (List.count 'b') hvu
  have hab : List.count 'b' "ab".toList = 1 := by decide
  have haa : List.count 'b' "aa".toList = 0 := by decide
  simp only [List.count_append] at h₁ h₂
  omega
