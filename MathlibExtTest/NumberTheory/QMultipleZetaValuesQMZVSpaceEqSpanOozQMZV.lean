/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QMultipleZetaValuesQMZVSpaceEqSpanOozQMZV

/-!
# Tests of the Ohno–Okuda–Zudilin spanning sets

These examples use `MetaMathlibExt.qMZVSpace_eq_span_oozQMZV` for positive
indices, an index with a zero tail, and general qMZVs with mixed numerators.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Proposition 10 (`integers-2024-A6-prop-10`).
-/

namespace MathlibExtTest.NumberTheory.QMultipleZetaValuesQMZVSpaceEqSpanOozQMZV

open MetaMathlibExt

example : oozQMZV [3, 2] ∈ qMZVSpace 1 := by
  rw [qMZVSpace_eq_span_oozQMZV.1]
  exact Submodule.subset_span ⟨[3, 2], by simp, by simp, rfl⟩

example : oozQMZV [1, 0, 2] ∈ qMZVSpace 0 := by
  rw [qMZVSpace_eq_span_oozQMZV.2]
  exact Submodule.subset_span ⟨[1, 0, 2], by simp, rfl⟩

open Polynomial in
example : qMZV [(3, X ^ 2 + X), (2, X + 1)] ∈
    Submodule.span ℚ {f | ∃ k : List ℕ,
      (∀ a ∈ k, 1 ≤ a) ∧ (∀ a ∈ k.head?, 2 ≤ a) ∧ f = oozQMZV k} := by
  rw [← qMZVSpace_eq_span_oozQMZV.1]
  apply Submodule.subset_span
  refine ⟨[(3, X ^ 2 + X), (2, X + 1)], ?_, ?_, rfl⟩
  · have hfirst : (X ^ 2 + X : ℚ[X]).natDegree ≤ 2 :=
      natDegree_add_le_of_le (m := 2) (n := 2) (by simp) (by simp)
    have htail : (X + 1 : ℚ[X]).natDegree ≤ 1 :=
      natDegree_add_le_of_le (m := 1) (n := 1) (by simp) (by simp)
    simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, by simp⟩
  · simp

open Polynomial in
example : qMZV [(2, X ^ 2 - X), (0, C 5), (2, X ^ 2 + 1)] ∈
    Submodule.span ℚ {f | ∃ k : List ℕ,
      (∀ a ∈ k.head?, 1 ≤ a) ∧ f = oozQMZV k} := by
  rw [← qMZVSpace_eq_span_oozQMZV.2]
  apply Submodule.subset_span
  refine ⟨[(2, X ^ 2 - X), (0, C 5), (2, X ^ 2 + 1)], ?_, ?_, rfl⟩
  · have hfirst : (X ^ 2 - X : ℚ[X]).natDegree ≤ 2 :=
      natDegree_sub_le_of_le (m := 2) (n := 2) (by simp) (by simp)
    have htail : (X ^ 2 + 1 : ℚ[X]).natDegree ≤ 2 :=
      natDegree_add_le_of_le (m := 2) (n := 2) (by simp) (by simp)
    simp only [List.forall_mem_cons]
    exact ⟨hfirst, by simp, htail, by simp⟩
  · simp

end MathlibExtTest.NumberTheory.QMultipleZetaValuesQMZVSpaceEqSpanOozQMZV
